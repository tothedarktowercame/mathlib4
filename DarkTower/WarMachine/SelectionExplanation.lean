import DarkTower.WarMachine.SelectionBoundedChoice

/-!
Check every publication entry, guard count, profile and reached row against
the inputs. A budget refusal precedes all scoring. A refused menu has no
posterior. Rank is tested against the actual rank step, including its key.
This checks a typed record against supplied inputs, without authenticating
the publication or providing a serialisation of executable functions.
-/
namespace DarkTower.WarMachine.SelectionExplanation
open SelectionMissionEvidence
open SelectionBoundedChoice SelectionCandidateReading SelectionCascadeTrial
open SelectionMissionField SelectionMissionReading SelectionBenefitUnrealised
open CascadeSpec SelectionGOverCascades SelectionStepLists SelectionDraw
open DarkTower.AIF PolicyPrecision DarkTower.AIF.Carriers
open R20Step (Target Candidate cascadePick)
open scoped Classical
noncomputable section

structure Input (B O : Type) [DecidableEq B] (L : Library) (n : ℕ) where
  pub : LiveField.LiveFieldPublication
  roster : List (Row B)
  stated : B → Bool
  account : List (Entry B)
  disposed : SelectionBenefitUnrealised.dispose pub roster stated = .ok account
  d : StepCode L
  full : Full d (facts (intake account)) (field (intake account)) (Lookup B) n
  store : String → Option (R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
  obs : String → List O
  A : ProbabilityKernel R1ThreeAxes.BenefitState O
  promised : String → Bool
  linked : full.menu.link = (missionInputs store obs A promised (intake account)).1
  readings : full.menu.reading = (missionInputs store obs A promised (intake account)).2
  E : Habit (Policy (Fin n) 1)
  β : PolicyTemperature
  stopG : ℝ
  draw : Option Draw
  budget : ℕ

abbrev Result (n : ℕ) := Except (SelectionBudget.Refusal n) (SelectionBudget.Outcome n)
structure Line (B : Type) (n : ℕ) where
  index : Fin n
  patterns : Finset PatternId
  steps : List R20Step.SelectionStep
  rank : Bool
  pick : Option Target
  link : Option (Link B)
  reading : Option (Origin × ℝ)
  risk : Option ℝ
  novelty : Option ℝ
  G : SelectionMissionChoice.Score

structure Comparison (n : ℕ) where
  masses : List ENNReal
  eligible : Finset (Fin n)
  tied : Finset SelectionDecision.Alternative
  used : Option Draw

structure Explanation (B : Type) (n : ℕ) where
  ref : LiveField.FieldRef
  account : List (Entry B)
  counts : List ℕ
  support : List (PatternId × ℕ)
  profiles : List (List PatternId × List Target)
  rows : Option (List (Line B n))
  stopG : ℝ
  comparison : Option (Comparison n)
  outcome : Result n
  work : ℕ
  budget : ℕ
  ranking : Option (Target × ℕ × Bool × Option Target × List (Fin n × SelectionMissionChoice.Score))

variable {B O : Type} [DecidableEq B] {L : Library} {n : ℕ} (x : Input B O L n)
abbrev ledger := intake x.account
abbrev m := x.full.menu
abbrev cost := SelectionBoundedChoice.work x.d (facts (ledger x)) (field (ledger x))
def run := Bounded.run x.d (facts (ledger x)) (field (ledger x)) x.full x.E x.β x.stopG x.draw x.budget
def counts (xs : List (Entry B)) := List.ofFn fun i : Fin 7 => xs.countP (fun e => tag e.status == i.val)
def supports := x.d.order.filterMap fun i => (x.d.pattern i).map fun p =>
  (i, SelectionFieldReading.support (facts (ledger x)) (field (ledger x)) p)
def groups := (profiles x.d (facts (ledger x)) (field (ledger x))).map fun ps =>
  (ps, ((field (ledger x)).filter fun a => profile x.d (facts (ledger x)) a == ps).map (·.target))
def rankStep := SelectionRankEvidence.rankStep (rankKey (ledger x))
def readValue (t : Target) := (readFor x.store x.obs x.A x.promised
  ((atTarget (ledger x) t).map Row.id |>.getD "") (kind (ledger x) t)).toOption.map
  fun r => (r.origin, r.q)
def components (i : Fin n) : Option (ℝ × ℝ) := do
  let .ok _ ← score (m x) i | none
  let c ← SelectionCascadeTrial.source (m x) i
  let p := SelectionBenefitScore.pat ((m x).policies i)
  let law := CascadeEFE.push (CascadeEFE.prediction c.initial (CascadeCoApplyG.coKernel p) 1) c.observation
  return (∑ z, CascadeEFE.klTerm (law.mass () z) (((m x).C 0).mass () z),
    CascadeCoApplyGNovelty.expectedNovelty p c.counts c.initial 0)
theorem splitScore (h : Admitted (m x)) (i : Fin n) {g} (hg : score (m x) i = some (.ok g)) :
    (components x i).map (fun v => v.1 - v.2) = some g := by
  rw [components, hg, show SelectionCascadeTrial.source (m x) i = some (candidate (m x) h i)
    from (Option.some_get _).symm]
  exact congrArg some (SelectionCascadeTrial.terms _ h i hg).2
def line (i : Fin n) : Line B n :=
  let c := (rows x.d (facts (ledger x)) (field (ledger x))).get (Fin.cast x.full.size i)
  let steps := ((m x).policies i).steps
  let t := pick (m x) i
  ⟨i, c.units.image (·.pattern), steps, decide (rankStep x ∈ steps), t,
    t.map (kind (ledger x)), t.bind (readValue x), (components x i).map Prod.fst, (components x i).map Prod.snd, score (m x) i⟩
def lines := if cost x ≤ x.budget then some (List.ofFn (line x)) else none
def used : Result n → Option Draw
  | .ok ⟨_,_,.chosen _ _ _ d⟩ => d
  | _ => none
def compare (o : Result n) : Option (Comparison n) :=
  if cost x ≤ x.budget then
    if hn : n = 0 then none else if h : Admitted (m x) then
      letI : NeZero n := ⟨hn⟩
      some ⟨List.ofFn (mass (m x) h x.E x.β), Finset.univ.filter (SelectionDecision.eligible (m x) x.stopG),
        SelectionDecision.tied (m x) x.full.keys h x.E x.β x.stopG, used o⟩
    else none
  else none
def top := (cascadePick [rankStep x] (fun t => (facts (ledger x) t).giraffe) (field (ledger x))).map (·.target)
def chosen : Result n → Option Target
  | .ok ⟨_,_,.chosen a _ _ _⟩ => (ofLex a).1
  | _ => none
def ranking (o : Result n) := (chosen o).map fun t =>
  let rs := (lines x).getD []
  (t, rankKey (ledger x) t, rs.any (fun r => r.rank && r.pick == some t), top x,
    (rs.filter (fun r => r.pick == top x)).map fun r => (r.index, r.G))

def write (o : Result n) : Explanation B n :=
  ⟨x.pub.ref, x.account, counts x.account, supports x, groups x, lines x, x.stopG,
    compare x o, o, cost x, x.budget, ranking x o⟩

def explain := write x (run x)

structure Valid (e : Explanation B n) : Prop where
  ref : e.ref = x.pub.ref
  account : e.account = x.account
  counts : e.counts = counts x.account
  support : e.support = supports x
  profiles : e.profiles = groups x
  rows : e.rows = lines x
  stopG : e.stopG = x.stopG
  comparison : e.comparison = compare x (run x)
  outcome : e.outcome = run x
  work : e.work = cost x
  budget : e.budget = x.budget
  ranking : e.ranking = ranking x (run x)

theorem sound {e} (h : Valid x e) : e.outcome = Bounded.run _ _ _ x.full x.E x.β x.stopG x.draw x.budget :=
  h.outcome
theorem complete : Valid x (explain x) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem unique {e f} (h : Valid x e) (k : Valid x f) : e = f := by
  cases e; cases f; cases h; cases k; simp_all

def rankFlags (e : Explanation B n) :=
  (e.ranking.map fun r => decide (some r.1 = r.2.2.2.1),
   (e.rows.getD []).any fun r => r.rank && (e.comparison.any fun c => decide (r.index ∈ c.eligible)))

theorem rankReadOff {e} (h : Valid x e) :
    rankFlags e = ((chosen (run x)).map fun t => decide (some t = top x),
      ((lines x).getD []).any fun r => r.rank && (compare x (run x)).any
        (fun c => decide (r.index ∈ c.eligible))) := by
  rw [rankFlags, h.ranking, h.rows, h.comparison, ranking, Option.map_map]
  rfl

namespace Example
open SelectionMissionField.Example (pub rs s a b c d e)
open SelectionMissionReading.Example (empty quiet absent)
open SelectionFieldReading.Example (code lib)
open SelectionBenefitScore (policy)
open SelectionR1
abbrev A := SelectionBenefitRequired.Example.m
abbrev C := SelectionBenefitUnrealised.Example.m
abbrev G := SelectionBenefitRequired.Example.G
def first (β : PolicyTemperature) (stop : ℝ) : Input String Bool lib 1 :=
  ⟨pub, rs, s, [entry s rs a,entry s rs b,entry s rs c,entry s rs d,entry s rs e],
    by simp only [SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.Example.disposed]; rfl,
    code, SelectionBoundedChoice.Example.second, empty, quiet, R1ThreeAxesWitness.pendingReading, absent,
    rfl,rfl,Habit.uniform _,β,stop,none,42⟩
def second (β : PolicyTemperature) (stop : ℝ) : Input String Bool lib 1 :=
  ⟨SelectionBenefitUnrealised.Example.pub', SelectionBenefitUnrealised.Example.roster, SelectionBenefitUnrealised.Example.stated,
    SelectionBenefitUnrealised.Example.account, SelectionBenefitUnrealised.Example.disposed, code,
    SelectionBoundedChoice.Example.first, empty, quiet, R1ThreeAxesWitness.pendingReading, absent,
    rfl,rfl,Habit.uniform _,β,stop,none,23⟩
variable (β : PolicyTemperature) (stop : ℝ)
abbrev one := first β stop
abbrev two := second β stop
theorem refused :
    explain (two β stop) = ⟨⟨"run","hash"⟩, SelectionBenefitUnrealised.Example.account,
      [1,1,0,0,0,2,2], [(0,1),(1,0),(2,0),(3,0),(4,0)], [([0],[1])],
      none, stop, none, .error (.overBudget 24 23), 24,23,none⟩ := by
  have hw : cost (two β stop) = 24 := SelectionBenefitUnrealised.Example.cost
  have ho : run (two β stop) = .error (.overBudget 24 23) := SelectionBoundedChoice.Example.at23 β stop
  simp only [explain,write,lines,compare,hw,ho,show (two β stop).budget = 23 from rfl,
    if_neg (by decide : ¬ 24 ≤ 23),ranking,chosen,Option.map_none]
  have hg : groups (two β stop) = [([0],[1])] := by
    unfold groups
    rw [show profiles (two β stop).d (facts (ledger (two β stop))) (field (ledger (two β stop))) = [[0]]
      from SelectionBenefitUnrealised.Example.profilesNow.2]
    rfl
  rw [hg]
  rfl
theorem omitted : ¬ Valid (one β stop) {explain (one β stop) with account := (one β stop).account.tail} := by
  intro h
  have eq := congrArg List.length h.account
  exact (by decide : 4 ≠ 5) eq
theorem altered : ¬ Valid (one β stop) {explain (one β stop) with
    rows := some [{line (one β stop) 0 with G := some (.ok (G + 1))}]} := by
  intro h
  have eq := h.rows
  rw [lines, if_pos (show cost (one β stop) ≤ (one β stop).budget from SelectionBenefitRequired.Example.cost.le),
    List.ofFn_succ, List.ofFn_zero] at eq
  have hg := congrArg Line.G (List.cons.inj (Option.some.inj eq)).1
  change some (.ok (G + 1)) = score A 0 at hg
  rw [SelectionBenefitRequired.Example.scoreNow.2] at hg
  exact (ne_of_gt (lt_add_one G)) (Except.ok.inj (Option.some.inj hg))

def readyLine : Line String 1 :=
  ⟨0,{0},[.readyGate],false,some 1,some (.single "x"),some (.prior,3/5),
    some (riskTwo (3/5) (11/23) (1/23)),some (1/4),some (.ok G)⟩
def valid : Admitted A := fun i => by fin_cases i; exact ⟨_,SelectionBenefitRequired.Example.scoreNow.2⟩
theorem parts : components (one β stop) 0 = some (riskTwo (3/5) (11/23) (1/23),1/4) := by
  have t := (SelectionCascadeTrial.terms A valid 0 SelectionBenefitRequired.Example.scoreNow.2).2
  have nov : info A valid 0 = 1/4 := by
    change CascadeCoApplyGNovelty.expectedNovelty (SelectionBenefitScore.pat policy) (fun _ => (1,1))
      (SelectionBenefitScore.benefitCandidate policy {SelectionToken.ready}
        (belowMass R1ThreeAxesWitness.uniform) (belowMass_mem _).1 (belowMass_mem _).2 .focused).initial 0 = _
    simp only [CascadeCoApplyGNovelty.expectedNovelty, CascadeEFE.prediction, SelectionBenefitScore.benefitCandidate,
      CascadeEFE.finiteKernel, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [SelectionBenefitScore.frontier, SelectionBenefitScore.front]
    simp [SelectionGOverChains.novelty_11]; ring
  rw [nov] at t
  have r := sub_left_inj.mp t
  change components (one β stop) 0 = _
  unfold components
  rw [show m (one β stop) = A from rfl, SelectionBenefitRequired.Example.scoreNow.2]
  exact congrArg some (Prod.ext r nov)

theorem rowValue : line (one β stop) 0 = readyLine := by
  have hp := (List.map_eq_cons_iff.mp SelectionBenefitRequired.Example.shape)
  obtain ⟨z,zs,hz,eq,tail⟩ := hp
  rw [List.map_eq_nil_iff.mp tail] at hz
  have pat : ((rows (one β stop).d (facts (ledger (one β stop))) (field (ledger (one β stop)))).get
      (Fin.cast (one β stop).full.size 0)).units.image (·.pattern) = {0} := by
    change ((rows code A.facts A.field).get _).units.image _ = _
    change rows code A.facts A.field = [z] at hz
    simp [hz,eq]
  have nr : rankStep (one β stop) ∉ (A.policies 0).steps := by
    change R20Step.SelectionStep.order _ ∉ [.readyGate]
    simp
  simp only [line, readyLine, parts, pat, show m (one β stop) = A from rfl, nr, decide_false,
    SelectionBenefitRequired.Example.scoreNow.1,SelectionBenefitRequired.Example.scoreNow.2]
  simp only [Option.bind_some]
  rw [show readValue (one β stop) 1 = some (.prior, 3/5) from by
    change some (Origin.prior, belowMass R1ThreeAxesWitness.uniform) = _
    rw [priorQ]]
  rfl

theorem singleMass : mass A valid (Habit.uniform _) β 0 = 1 := by
  rw [taskMass _ _ _ _ (fun _ => G) (fun i => by fin_cases i; exact SelectionBenefitRequired.Example.scoreNow.2)]
  simp [extendedPolicyPosterior, extendedPolicyWeight, Habit.uniform]
  apply ENNReal.div_self <;> simp [← EReal.coe_mul]

theorem accepted (h : G < stop) :
    explain (one β stop) = ⟨⟨"run","hash"⟩, (one β stop).account,
      [2,1,0,0,0,2,0], [(0,2),(1,0),(2,0),(3,0),(4,0)], [([0],[1,2])],
      some [readyLine], stop, some ⟨[1],{0},{SelectionDecision.key A SelectionBenefitRequired.Example.keys 0},none⟩,
      .ok ⟨42,42,.chosen (SelectionDecision.key A SelectionBenefitRequired.Example.keys 0)
        {0} {SelectionDecision.key A SelectionBenefitRequired.Example.keys 0} none⟩,
      42,42,some (1,2,false,some 2,[])⟩ := by
  have hw : cost (one β stop) = 42 := SelectionBenefitRequired.Example.cost
  have ho := SelectionBoundedChoice.Example.at42 β stop h
  change run (one β stop) = _ at ho
  have hg : groups (one β stop) = [([0],[1,2])] := by
    unfold groups
    rw [show profiles (one β stop).d (facts (ledger (one β stop))) (field (ledger (one β stop))) = [[0]]
      from SelectionBenefitRequired.Example.profilesNow.2.2]
    rfl
  have he : SelectionDecision.eligible A stop 0 := ⟨by rw [SelectionBenefitRequired.Example.scoreNow.1]; rfl,
    _, SelectionBenefitRequired.Example.scoreNow.2,h⟩
  simp only [explain,write,lines,compare,hw,ho,hg,show (one β stop).budget = 42 from rfl,
    if_pos le_rfl,
    List.ofFn_succ,List.ofFn_zero,rowValue,ranking,chosen,used,show m (one β stop) = A from rfl,
    show (one β stop).E = Habit.uniform _ from rfl,show (one β stop).β = β from rfl,singleMass]
  have ht : top (one β stop) = some 2 := by
    change (cascadePick _ _ _).map _ = _
    simp [cascadePick, R20Step.applySelectionCascade, R20Step.applySelectionStep,rankStep,
      SelectionRankEvidence.rankStep, show field (ledger (one β stop)) = [⟨1,1⟩,⟨2,1⟩] from rfl,
      show rankKey (ledger (one β stop)) 1 = 2 from rfl, show rankKey (ledger (one β stop)) 2 = 1 from rfl]
  have keyEq : (one β stop).full.keys = SelectionBenefitRequired.Example.keys := rfl
  simp [SelectionDecision.tied,SelectionDecision.best,show (one β stop).stopG = stop from rfl,
    show m (one β stop) = A from rfl, keyEq, he,readyLine,ht,show rankKey (ledger (one β stop)) 1 = 2 from rfl]
  refine ⟨rfl,rfl,rfl,⟨valid,?_⟩,rfl⟩
  rw [Finset.filter_singleton, if_pos ⟨he,le_rfl⟩, Finset.image_singleton]
  rfl

theorem flags (h : G < stop) : rankFlags (explain (one β stop)) = (some false,false) := by
  rw [accepted β stop h]
  rfl
end Example
end
end DarkTower.WarMachine.SelectionExplanation
