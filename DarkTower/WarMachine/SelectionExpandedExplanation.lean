import DarkTower.WarMachine.SelectionLumped
import DarkTower.WarMachine.SelectionBenefitObservations
/-!
The live explanation retains every structural row, including empty ones,
and every expanded pair. It checks the original steps, the two charges
and the actual decision. A budget refusal precedes the row evidence.
Publication, stop and decoder failures need a different input boundary.
-/
namespace DarkTower.WarMachine.SelectionExpandedExplanation
open SelectionSurvivors SelectionCascadeTrial SelectionGOverCascades
open SelectionExplanation (Input m ledger counts supports groups rankStep readValue top Comparison)
open SelectionMissionField (Link kind rankKey)
open SelectionMissionReading (Origin)
open SelectionLiveInputs (Live Failure)
open DarkTower.AIF Carriers PolicyPrecision
open R20Step (Target SelectionStep)
open scoped Classical
noncomputable section
structure Structural (n : ℕ) where
  index : Fin n
  patterns : List SelectionPattern
  steps : List SelectionStep
  survivors : List Target
  tied : List Target
  ordered : Bool
  rank : Bool
structure Alternative (B : Type) (n : ℕ) where
  pair : Fin n × Target
  link : Link B
  reading : Option (Origin × ℝ)
  risk : Option ℝ
  novelty : Option ℝ
  G : SelectionMissionChoice.Score
  chance : ℝ
  key : SelectionLumped.Key
  preference : Fin 1 → ProbabilityKernel Unit CTauClassPreference.EndingClass
abbrev Result (p : ℕ) := Except (Failure p) (SelectionBudget.Outcome p)
structure Explanation (B : Type) (n p : ℕ) where
  ref : LiveField.FieldRef
  account : List (SelectionBenefitUnrealised.Entry B)
  counts : List ℕ
  support : List (CascadeSpec.PatternId × ℕ)
  profiles : List (List CascadeSpec.PatternId × List Target)
  rows : Option (List (Structural n))
  alternatives : Option (List (Alternative B n))
  stopG : ℝ
  comparison : Option (Comparison p)
  outcome : Result p
  original : ℕ
  added : ℕ
  budget : ℕ
  ranking : Option (Target × ℕ × Bool × Bool × Option Target × List (Fin p × SelectionMissionChoice.Score))
variable {B O : Type} [DecidableEq B] {L : CascadeSpec.Library} {n : ℕ} (x : Input B O L n)
abbrev P := N (m x)
abbrev y := expand (m x)
def run := liveRun (m x) x.d x.β x.draw x.budget
def ordered : SelectionStep → Bool
  | .order _ | .byUnblocks | .byCone => true
  | _ => false
def structural (i : Fin n) : Structural n :=
  let p := (m x).policies i
  ⟨i,p.patterns,p.steps,(survivors (m x) i).map (·.target),bestTied (m x) i,
    p.steps.any ordered,decide (rankStep x ∈ p.steps)⟩
def components (j : Fin (P x)) : Option (ℝ × ℝ) := do
  let .ok _ ← score (y x) j | none
  let c ← SelectionCascadeTrial.source (y x) j
  let p := SelectionBenefitScore.pat ((y x).policies j)
  let law := forecastOf (y x) j c
  return (∑ z, CascadeEFE.klTerm (law z) (((y x).C 0).mass () z),
    CascadeCoApplyGNovelty.expectedNovelty p c.counts c.initial 0)
def alternative (j : Fin (P x)) : Alternative B n :=
  let u := (pairs (m x)).get j
  ⟨u,kind (ledger x) u.2,readValue x u.2,(components x j).map Prod.fst,
    (components x j).map Prod.snd,score (y x) j,
    SelectionLumped.chanceAt (m x) j,SelectionLumped.label (m x) j,(m x).C⟩

def Alternative.recompute (a : Alternative B n) :=
  SelectionLumped.evaluate a.preference a.key a.chance

theorem recompute (j : Fin (P x)) : (alternative x j).G = (alternative x j).recompute :=
  SelectionLumped.scoredBy (m x) j
def reached {T : Type} (xs : List T) := if work (m x) x.d ≤ x.budget then some xs else none
def used {p} : Result p → Option SelectionDraw.Draw
  | .ok ⟨_,_,.chosen _ _ _ d⟩ => d
  | _ => none
def chosen {p} : Result p → Option Target
  | .ok ⟨_,_,.chosen a _ _ _⟩ => (ofLex a).1
  | _ => none
def compare (o : Result (P x)) : Option (Comparison (P x)) :=
  if work (m x) x.d ≤ x.budget then
    if hn : P x = 0 then none else if h : Admitted (y x) then
      letI : NeZero (P x) := ⟨hn⟩
      some ⟨List.ofFn (mass (y x) h (Habit.uniform _) x.β),
        Finset.univ.filter (SelectionDecision.eligible (y x) x.stopG),
        SelectionDecision.tied (y x) (keys (m x)) h (Habit.uniform _) x.β x.stopG, used o⟩
    else none
  else none
def ranking (o : Result (P x)) := (chosen o).map fun t =>
  let readRank := fun j : Fin (P x) => (structural x ((pairs (m x)).get j).1).rank
  let chosenRank := match o with
    | .ok ⟨_,_,.chosen _ js _ _⟩ => js.toList.any readRank
    | _ => false
  (t, rankKey (ledger x) t, (List.ofFn (structural x)).any (·.rank), chosenRank, top x,
    ((List.finRange (P x)).filter fun j => pick (y x) j == top x).map fun j => (j,score (y x) j))
def added := P x * (SelectionBudget.longest x.d * L.card * (m x).field.length + L.card)
def original := SelectionBoundedChoice.work x.d (m x).facts (m x).field
def write (o : Result (P x)) : Explanation B n (P x) :=
  ⟨x.pub.ref,x.account,counts x.account,supports x,groups x,reached x (List.ofFn (structural x)),
    reached x (List.ofFn (alternative x)),x.stopG,compare x o,o,original x,added x,x.budget,ranking x o⟩
def explain := write x (run x)
structure Valid (e : Explanation B n (P x)) : Prop where
  live : Live x
  ref : e.ref = x.pub.ref
  account : e.account = x.account
  counts : e.counts = counts x.account
  support : e.support = supports x
  profiles : e.profiles = groups x
  rows : e.rows = reached x (List.ofFn (structural x))
  alternatives : e.alternatives = reached x (List.ofFn (alternative x))
  stopG : e.stopG = x.stopG
  comparison : e.comparison = compare x (run x)
  outcome : e.outcome = run x
  original : e.original = original x
  added : e.added = added x
  budget : e.budget = x.budget
  ranking : e.ranking = ranking x (run x)
theorem sound {e} (h : Valid x e) :
    chosen e.outcome = chosen (liveRun (m x) x.d x.β x.draw x.budget) :=
  congrArg chosen h.outcome
theorem complete (h : Live x) : Valid x (explain x) :=
  ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem unique {e f} (h : Valid x e) (k : Valid x f) : e = f := by
  cases e; cases f; cases h; cases k; simp_all
theorem recorded {e} (h : Valid x e) {xs} (eq : e.alternatives = some xs) :
    ∀ a ∈ xs, a.G = a.recompute := by
  rw [h.alternatives,reached] at eq
  split at eq
  · cases eq
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact recompute _ _
  · cases eq

theorem everyTied (i : Fin n) (t : Target) (h : t ∈ bestTied (m x) i) :
    ∃! j : Fin (P x), (alternative x j).pair = (i,t) := by
  have nd : (pairs (m x)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun a _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
      (Finset.sort_nodup _ _),?_⟩
    apply (List.nodup_finRange n).imp
    intro a b ne u ha hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,e⟩ := List.mem_map.mp hb
    exact ne (Prod.mk.inj e).1.symm
  obtain ⟨j,hj⟩ := List.get_of_mem (show (i,t) ∈ pairs (m x) from
    List.mem_flatMap.mpr ⟨i,by simp,List.mem_map_of_mem h⟩)
  exact ⟨j,hj,fun _ e => nd.get_inj_iff.mp (e.trans hj.symm)⟩
theorem lift {p q : ℕ} (a : Except (SelectionDecision.Refusal p) (SelectionDecision.Outcome p))
    (b : Except (SelectionDecision.Refusal q) (SelectionDecision.Outcome q)) (e : p = q) (he : a ≍ b) (w budget) :
    chosen (receipt w budget a) = chosen (receipt w budget b) := by
  subst q; rw [eq_of_heq he]
theorem noHead {e} (h : Valid x e) (ys) (hp : (m x).field.Perm ys) :
    chosen e.outcome = chosen (liveRun {m x with field := ys} x.d x.β x.draw x.budget) := by
  let z := {m x with field := ys}
  have eq : pairs z = pairs (m x) := by
    unfold pairs; simp only [z,tiedPerm _ _ hp]
  have hw : work z x.d = work (m x) x.d := by
    unfold work SelectionBoundedChoice.work SelectionCandidateReading.work
      SelectionCandidateReading.constructionWork SelectionCandidateReading.rows SelectionCandidateReading.raw
    rw [eq]
    simp only [z, ← SelectionCandidateReading.orderFree x.d (m x).facts _ hp, hp.length_eq]
  rw [sound x h]
  change chosen (liveRun (m x) _ _ _ _) = chosen (liveRun z _ _ _ _)
  unfold liveRun
  rw [hw]
  split
  · rfl
  · change chosen _ = chosen (match SelectionLiveInputs.stopScore (m x).facts 1 (m x).C with
      | .error d => .error (.inl d)
      | .ok g => receipt _ _ (SelectionDecision.run (expand z) (keys z) _ _ g _))
    cases t : SelectionLiveInputs.stopScore (m x).facts 1 (m x).C with
    | error d => rfl
    | ok g =>
      exact lift _ _ (congrArg List.length eq.symm) (decisionFree _ _ hp x.β g x.draw).symm _ _
namespace Example
open SelectionSurvivors.Example (A M k stop)
open SelectionBenefitRequired.Example (G)
open SelectionFieldReading.Example (lib code)
open SelectionMissionReading.Example (empty absent)
abbrev temp : PolicyTemperature := ⟨1,one_pos⟩
def first := {SelectionLiveInputs.Example.one temp with draw := some ⟨0⟩, budget := 92}
def short := {first with budget := 91}
theorem target {p q} (u : Result p) (v : Result q) (e : p = q) (h : u ≍ v) : chosen u = chosen v := by
  subst q; rw [eq_of_heq h]
theorem accepted : Valid first (explain first) ∧ chosen (explain first).outcome = some 1 ∧
    (explain first).original = 42 ∧ (explain first).added = 50 ∧
    (∀ i : Fin 2, score M i = some (.ok G) ∧
      mass M SelectionSurvivors.Example.ok (Habit.uniform _) temp i = 1/2) ∧
    SelectionDecision.tied M k SelectionSurvivors.Example.ok (Habit.uniform _) temp stop = {SelectionDecision.Example.a,SelectionDecision.Example.b} := by
  refine ⟨complete _ (SelectionLiveInputs.Example.firstLive temp),?_,SelectionBenefitRequired.Example.cost,
    ?_,fun i => ⟨SelectionSurvivors.Example.scores i,SelectionSurvivors.Example.masses _ i⟩,
    SelectionSurvivors.Example.tied _⟩
  · change chosen (run first) = _
    rw [target (run first) _ (congrArg List.length SelectionSurvivors.Example.two) (SelectionSurvivors.Example.atLimit temp (some ⟨0⟩)),
      SelectionSurvivors.Example.draw,SelectionDecision.Example.draws.1]
    rfl
  · change (pairs A).length * (SelectionBudget.longest code * lib.card * A.field.length + lib.card) = _
    rw [SelectionSurvivors.Example.two,show SelectionBudget.longest code = 2 by decide +kernel]
    rfl
theorem refused : Valid short (explain short) ∧ (explain short).outcome = .error (.inr (.overBudget 92 91)) ∧
    (explain short).rows = none ∧ (explain short).alternatives = none := by
  refine ⟨complete _ (SelectionLiveInputs.Example.firstLive temp),SelectionSurvivors.Example.threshold temp (some ⟨0⟩),?_,?_⟩
  all_goals simp only [explain,write,reached,show work (m short) short.d = 92 from SelectionSurvivors.Example.cost,
    show short.budget = 91 from rfl,if_neg (by decide : ¬ 92 ≤ 91)]
theorem wrongStop : ¬ Valid {first with stopG := 0} (explain {first with stopG := 0}) :=
  fun h => (SelectionLiveInputs.Example.control temp).1 h.live
def zero : Fin (P first) := ⟨0, by rw [show P first = 2 from congrArg List.length SelectionSurvivors.Example.two]; decide⟩
theorem omitted : ¬ Valid first {explain first with alternatives := some [alternative first zero]} := by
  intro h
  have e := h.alternatives
  rw [reached,if_pos (show work (m first) first.d ≤ first.budget from SelectionSurvivors.Example.cost.le)] at e
  have len := congrArg List.length (Option.some.inj e)
  rw [List.length_ofFn,show P first = 2 from congrArg List.length SelectionSurvivors.Example.two] at len
  exact (by decide : 1 ≠ 2) len
theorem altered : ¬ Valid first {explain first with alternatives := some (List.ofFn fun j =>
    if j = zero then {alternative first j with G := some (.ok (G+1))} else alternative first j)} := by
  intro h
  have e := h.alternatives
  rw [reached,if_pos (show work (m first) first.d ≤ first.budget from SelectionSurvivors.Example.cost.le)] at e
  have eq := congrFun (List.ofFn_injective (Option.some.inj e)) zero
  rw [if_pos rfl] at eq
  have hg := congrArg Alternative.G eq
  change some (.ok (G+1)) = score (y first) zero at hg
  have pair : (pairs (m first)).get zero = (0,1) := by
    apply Option.some.inj
    rw [List.get_eq_getElem, ← List.getElem?_eq_getElem zero.isLt, show pairs (m first) = [(0,1),(0,2)] from SelectionSurvivors.Example.two]
    rfl
  unfold score at hg
  rw [scoreAt, pair] at hg
  have g : (atTarget (m first) 0 1).2 = some (.ok G) := SelectionBenefitRequired.Example.scoreNow.2
  rw [g] at hg
  exact (ne_of_gt (lt_add_one G)) (Except.ok.inj (Option.some.inj hg))
open SelectionMissionField.Example (pub a b c d e s)
open SelectionBenefitUnrealised (intake)
open SelectionBenefitObservations (reports decode)
def c' := {c with kind := .single "y", mission := {c.mission with link := some "y"}}
def rs := [d,c',e,a,b]
def account : List (SelectionBenefitUnrealised.Entry String) :=
  [⟨a,.old (.old .candidate),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,⟨c',.old (.old .candidate),["y"]⟩,
    ⟨d,.old .noBenefitStated,[]⟩,⟨e,.old (.old .delivered),[]⟩]
theorem disposed : SelectionBenefitUnrealised.dispose pub rs s = .ok account := by
  simp only [SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,SelectionMissionField.dispose,
    SelectionMissionField.ids,SelectionMissionField.sorted,pub,rs,a,b,c,c',d,e,SelectionMissionField.Example.row,
    SelectionMissionField.Row.id,List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,List.foldr_nil,
    List.orderedInsert,String.le_iff_toList_le]
  rfl
def obs (z : ℕ) (v : String) := if v = "c" then reports z else []
def base (z : ℕ) := SelectionMissionEvidence.missionMenu empty (obs z) R1ThreeAxesWitness.pendingReading absent
  (intake account) (fun _ : Fin 1 => SelectionBenefitScore.policy) 1 R20Step.outerExampleRelation SelectionBenefitScore.pref
theorem inputs (z) : (base z).facts = A.facts ∧ (base z).field = A.field := by
  refine ⟨?_,rfl⟩
  funext t
  rcases t with _ | _ | _ | t <;> rfl
def second (z : ℕ) : Input String Bool lib 1 :=
  ⟨pub,rs,s,account,disposed,code,SelectionBoundedChoice.Example.single (base z)
    ⟨SelectionDecision.code,fun _ _ _ _ => rfl⟩ (by rw [(inputs z).1,(inputs z).2]; exact SelectionBenefitRequired.Example.compiled) (fun _ => rfl),
    empty,obs z,R1ThreeAxesWitness.pendingReading,absent,rfl,rfl,Habit.uniform _,temp,stop,none,92⟩
def history (z : ℕ) := (List.range z).map fun i : ℕ =>
  (⟨if i = 0 then "c" else toString i,["y"],1,.started⟩ : SelectionBenefitObservations.Record String)
theorem decoded : decode (history 1) "y" = .ok (obs 1 "c") := by decide +kernel
abbrev pairMenu (z) := pack (base z) [(0,1),(0,2)]
def key (z) : SelectionDecision.Keying (pairMenu z) := ⟨SelectionDecision.code,fun i j hp _ => by
  fin_cases i <;> fin_cases j <;> first | rfl | cases hp⟩
def g (z : ℕ) (i : Fin 2) := if i = 0 then G else
  SelectionR1.riskTwo (SelectionBenefitObservations.q z) (11/23) (1/23) - 1/4
theorem pairScores (z : ℕ) (i : Fin 2) : score (pairMenu z) i = some (.ok (g z i)) := by
  fin_cases i
  · exact SelectionSurvivors.Example.scores 0
  · have h := SelectionBenefitObservations.priorCount "c" z
    unfold SelectionBenefitObservations.prior at h
    change (SelectionMissionReading.readAt empty (obs z) R1ThreeAxesWitness.pendingReading absent
      (.single "c")).toOption.map SelectionMissionReading.Read.q = _ at h
    cases t : SelectionMissionReading.readAt empty (obs z) R1ThreeAxesWitness.pendingReading absent (.single "c") with
    | error d => rw [t] at h; cases h
    | ok r =>
      rw [t] at h
      have read : (base z).reading ("c",.inl "y") = r.belief := by
        change ((SelectionMissionReading.readAt empty (obs z) _ _ (.single "c")).map _).toOption.bind _ = _
        rw [t]; rfl
      have someB : ∃ v, r.belief = some v := by
        simp only [SelectionMissionReading.readAt] at t
        split_ifs at t <;> cases t <;> exact ⟨_,rfl⟩
      obtain ⟨v,hv⟩ := someB
      rw [hv] at read
      unfold score row
      rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intro t ht; rfl)]
      change ((base z).reading ("c",.inl "y")).map _ = _
      rw [read,Option.map_some]
      change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionToken.ready}
        (SelectionR1.belowMass v) (SelectionR1.belowMass_mem v).1 (SelectionR1.belowMass_mem v).2 .focused 1 SelectionBenefitScore.pref) = _
      rw [SelectionBenefitScore.score]
      change some r.q = _ at h
      rw [SelectionMissionReading.Read.q,hv] at h
      simp only [Option.elim_some] at h
      simp [g,Option.some.inj h]
def admitted (z) : Admitted (pairMenu z) := fun i => ⟨_,pairScores z i⟩
theorem masses (z) (i : Fin 2) : mass (pairMenu z) (admitted z) (Habit.uniform _) temp i =
    extendedPolicyPosterior temp (Habit.uniform (Policy (Fin 2) 1)) (fun _ => 0)
      (fun π => ↑(g z (π 0))) (fun _ => i) :=
  taskMass _ _ _ _ _ (pairScores z) i
theorem winner (z) (h : g z 1 < G) :
    SelectionDecision.run (pairMenu z) (key z) (Habit.uniform _) temp stop none =
      .ok (.chosen SelectionDecision.Example.b {1} {SelectionDecision.Example.b} none) := by
  have win : SelectionDecision.eligible (pairMenu z) stop 1 :=
    ⟨by rfl,_,pairScores z 1,h.trans SelectionLiveInputs.Example.lower⟩
  have lt : mass (pairMenu z) (admitted z) (Habit.uniform _) temp 0 <
      mass (pairMenu z) (admitted z) (Habit.uniform _) temp 1 :=
    massLt _ _ _ _ _ (pairScores z) (fun _ => rfl) one_pos h
  have tied : SelectionDecision.tied (pairMenu z) (key z) (admitted z) (Habit.uniform _) temp stop =
      {SelectionDecision.Example.b} := by
    have e : Finset.univ.filter (SelectionDecision.best (pairMenu z) (admitted z) (Habit.uniform _) temp stop) = {1} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_singleton,Finset.mem_univ,true_and]
      fin_cases i
      · exact iff_of_false (fun h => lt.not_ge (h.2 1 win)) (by decide)
      · exact iff_of_true ⟨win,fun j _ => by fin_cases j; exact lt.le; exact le_rfl⟩ rfl
    rw [SelectionDecision.tied,e,Finset.image_singleton]; rfl
  have group : SelectionDecision.group (pairMenu z) (key z) SelectionDecision.Example.b = {1} := by
    ext i; simp only [SelectionDecision.group,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    fin_cases i
    · exact iff_of_false (by intro h; cases h) (by decide)
    · exact iff_of_true rfl rfl
  rw [SelectionDecision.run,dif_neg (by decide),dif_pos (admitted z)]
  rw [SelectionDecision.decide,if_neg (show (pairMenu z).field ≠ [] from List.cons_ne_nil _ _),
    if_neg (not_not.mpr ⟨1,win⟩),tied]
  simp [SelectionDecision.drawAt,group]
theorem lower : g 1 1 < G := by
  change SelectionR1.riskTwo (SelectionBenefitObservations.q 1) _ _ - _ < SelectionR1.riskTwo (3/5) _ _ - _
  rw [SelectionBenefitObservations.numbers.2.1,SelectionR1.riskTwo,SelectionR1.riskTwo]
  have h := (SelectionMissionScore.tangent (3/5) (5/7) (by norm_num) (by norm_num)).1
  have k := (SelectionMissionScore.tangent (1-3/5) (1-5/7) (by norm_num) (by norm_num)).1
  rw [show (3/5)/(5/7 : ℝ) = (3/5)/(11/23) / ((5/7)/(11/23)) by norm_num,Real.log_div (by norm_num) (by norm_num)] at h
  rw [show (1-3/5)/(1-5/7 : ℝ) = (1-3/5)/(1/23) / ((1-5/7)/(1/23)) by norm_num,Real.log_div (by norm_num) (by norm_num)] at k
  linarith [Real.log_lt_log (by norm_num : 0 < (5/7)/(11/23 : ℝ)) (by norm_num : (5/7)/(11/23 : ℝ) < (1-5/7)/(1/23))]
theorem single : Valid (second 1) (explain (second 1)) ∧ chosen (explain (second 1)).outcome = some 2 := by
  refine ⟨complete _ ⟨SelectionLiveInputs.Example.value _,rfl⟩,?_⟩
  have ep : pairs (base 1) = [(0,1),(0,2)] := SelectionSurvivors.Example.two
  have ew : work (base 1) code = 92 := by
    rw [work,ep,(inputs 1).1,(inputs 1).2,show SelectionBudget.longest code = 2 by decide +kernel]
    exact congrArg (· + 50) SelectionBenefitRequired.Example.cost
  change chosen (liveRun (base 1) code temp none 92) = _
  have hs : SelectionLiveInputs.stopScore (base 1).facts 1 (base 1).C = .ok stop := by
    have e : (SelectionLiveInputs.stopScore (base 1).facts 1 (base 1).C).toOption = some stop :=
      SelectionLiveInputs.Example.value _
    cases t : SelectionLiveInputs.stopScore (base 1).facts 1 (base 1).C <;> simp [t,Except.toOption] at e
    rw [e]
  have pm : expand (base 1) ≍ pairMenu 1 := packEq _ ep
  rw [sameWithin _ _ _ _ _ ew.le hs, lift _ _ (congrArg List.length ep)
    (runCongr (congrArg List.length ep) pm (keys _) (key 1) rfl temp stop none),winner 1 lower]
  rfl
end Example
end
end DarkTower.WarMachine.SelectionExpandedExplanation
