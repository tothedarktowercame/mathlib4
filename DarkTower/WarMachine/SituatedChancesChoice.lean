import DarkTower.WarMachine.WholeClickQuotedLemma

/-! # The situated comparison with supplied chances

This is the whole-set comparison. The menu, dependency checks, split part
shares, cost table, preference, and tie order are the live ones.
-/

namespace DarkTower.WarMachine.SituatedChancesChoice

open DarkTower.AIF DarkTower.AIF.CascadeBuild
open LifecycleClick (Action ViewOn SavedOn actions delivered)
open LifecycleFirstFit (Catalogue)
open LifecycleFirstStep.Defaults (provisional)
open SituatedTypingChoice.Forecast (pass passing)
open scoped Classical
noncomputable section

def Chance := {q : ℝ // 0 ≤ q ∧ q ≤ 1}

structure ReviewLaw where
  adequate : Bool → Chance

@[ext] structure Chances {V : Type} [Fintype V] [DecidableEq V] (fits : Catalogue V) where
  request : String → Chance
  typing : SituatedMissionTrial.I fits → Chance
  fill : String → ℚ
  question : String → Chance
  review : Option ReviewLaw := none

variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V)

def today : Chances fits where
  request i := ⟨SituatedHandOver.requestChance s i, SituatedHandOver.requestBounds s i⟩
  typing i := ⟨SituatedHandOver.requestChance s (fits.get i).1.rowId,
    SituatedHandOver.requestBounds s _⟩
  fill i := LifecycleClick.prior s (.attemptFill i)
  question _ := ⟨SituatedHandOver.added, SituatedSplitRow.successBounds (.inl "" : SituatedSplitRow.Candidate V)⟩

/-- Use the supplied row values on the saved rows. Off the table use the
live default; a named fit is already indexed by the supplied catalogue. -/
def onSave (ch : Chances fits) : Chances fits :=
  let ids := s.mission.rows.map (·.hole.id)
  { ch with
    request := fun i => if i ∈ ids then ch.request i else (today fits s).request i
    fill := fun i => if i ∈ ids then ch.fill i else (today fits s).fill i
    question := fun i => if i ∈ ids then ch.question i else (today fits s).question i }

theorem onSave_today : onSave fits s (today fits s) = today fits s := by
  apply Chances.ext
  · funext i; simp [onSave]
  · rfl
  · funext i; simp [onSave]
  · funext i; simp [onSave]
  · rfl

theorem onSave_congr (x y : Chances fits)
    (request : ∀ i ∈ s.mission.rows.map (·.hole.id), x.request i = y.request i)
    (typing : ∀ i, x.typing i = y.typing i)
    (fill : ∀ i ∈ s.mission.rows.map (·.hole.id), x.fill i = y.fill i)
    (question : ∀ i ∈ s.mission.rows.map (·.hole.id), x.question i = y.question i)
    (review : x.review = y.review) : onSave fits s x = onSave fits s y := by
  apply Chances.ext
  · funext i
    by_cases h : i ∈ s.mission.rows.map (·.hole.id)
    · simpa only [onSave,if_pos h] using request i h
    · simp only [onSave,if_neg h]
  · exact funext typing
  · funext i
    by_cases h : i ∈ s.mission.rows.map (·.hole.id)
    · simpa only [onSave,if_pos h] using fill i h
    · simp only [onSave,if_neg h]
  · funext i
    by_cases h : i ∈ s.mission.rows.map (·.hole.id)
    · simpa only [onSave,if_pos h] using question i h
    · simp only [onSave,if_neg h]
  · exact review

section Review

open SituatedTypingChoice (Bits S O adequacy sumVerdicts)
open LifecycleHole (TypingVerdict)

local instance : Fintype TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

def ReviewLaw.channel (l : ReviewLaw) (b : Bool) : TypingVerdict → ℝ
  | .adequate => (l.adequate b).val
  | .inadequate => 1 - (l.adequate b).val

theorem ReviewLaw.channelNonneg (l : ReviewLaw) (b : Bool) (v : TypingVerdict) :
    0 ≤ l.channel b v := by
  cases v
  · exact (l.adequate b).property.1
  · exact sub_nonneg.mpr (l.adequate b).property.2

variable {A : Type}

def ReviewLaw.verdict (l : ReviewLaw) (p : Partial A Empty) (h : Bits A) :=
  match p.last with
  | none => noneDueMass (α := TypingVerdict)
  | some i => dueMass (l.channel (h i))

theorem ReviewLaw.nonneg (l : ReviewLaw) (p : Partial A Empty) (h : Bits A)
    (v : Option TypingVerdict) : 0 ≤ l.verdict p h v := by
  cases e : p.last <;> simp only [ReviewLaw.verdict,e]
  · exact noneDueMass_nonneg _
  · exact dueMass_nonneg (l.channelNonneg _) _

theorem ReviewLaw.total (l : ReviewLaw) (p : Partial A Empty) (h : Bits A) :
    ∑ v, l.verdict p h v = 1 := by
  cases e : p.last <;> simp only [ReviewLaw.verdict,e]
  · exact sum_noneDueMass
  · rw [sum_dueMass,sumVerdicts]
    simp [ReviewLaw.channel]

variable [Fintype A] [DecidableEq A]

def ReviewLaw.likelihood (l : ReviewLaw) (z : S V A Empty) (o : O V A Empty) :=
  SituatedMissionTrial.Provisional.reader.situatedOpenA z o.1 * l.verdict z.build.1 z.build.2.2 o.2

def readTrial {T : ℕ} (review : Option ReviewLaw) (t : SituatedFitRow.ModelTrial V A T) :
    SituatedFitRow.ModelTrial V A T :=
  match review with
  | none => t
  | some l =>
    { t with gen := { t.gen with model := { t.gen.model with
      A := l.likelihood
      A_nonneg := fun z o => mul_nonneg
        (SituatedMissionTrial.Provisional.reader.situatedOpenA_nonneg z o.1) (l.nonneg _ _ _)
      A_colsum := fun z => by
        rw [Fintype.sum_prod_type]
        simp only [ReviewLaw.likelihood, ← Finset.mul_sum, ReviewLaw.total, mul_one,
          Readers.situatedOpenA_sum] } } }

end Review

variable (ch : Chances fits)

def attempts : Finset String :=
  ((actions c s).biUnion fun a => match a with
    | .attemptFill i => {i}
    | _ => ∅).filter (fun i => LifecycleClick.liveWins s.current (ch.fill i))

def rate (i : String) := SituatedSplitRow.prob (ch.fill i)

theorem rateBounds (i : String) : 0 ≤ rate fits ch i ∧ rate fits ch i ≤ 1 :=
  SituatedSplitRow.bounds _

variable (rs : Finset String)

def entryChance : SituatedFitRow.Entry fits rs → Chance :=
  Sum.elim ch.typing (fun i => ch.request i.val)

def ordinary (rows : Finset String) :=
  SituatedHandOver.predict rows s.mission.wantOf (rate fits ch)
    (SituatedFitRow.yields fits s rs) (fun i => (entryChance fits ch rs i).val)
    (rateBounds fits ch) (fun i => (entryChance fits ch rs i).property)
    (SituatedHandOver.context s (SituatedFitRow.owner fits rs))

def named :=
  SituatedHandOver.predict (attempts c fits s ch) s.mission.wantOf (rate fits ch)
    (SituatedHandOver.yields fits s) (fun i => (ch.typing i).val)
    (rateBounds fits ch) (fun i => (ch.typing i).property)
    (SituatedHandOver.context s (fun i => (fits.get i).1.rowId))

section Split
open SituatedHandOver (mass massBy massByTotal massByPositive result weight)
open LifecycleSplit (Proposal)
open SituatedSplitRow (Candidate approval accepted parent work freshWork partRate grants installAll)

def declined (p : Proposal V) :=
  let rows := if parent p ∈ attempts c fits s ch then {parent p} else (∅ : Finset String)
  if SituatedHandOver.free s then mass s.mission.wantOf (rate fits ch) rows ∅
  else massBy (rate fits ch) rows (fun u => result s s u (fun _ => none) ∅)

theorem declinedPositive (p : Proposal V) (z : Finset V) :
    0 ≤ declined c fits s ch p z := by
  unfold declined
  split
  · exact massByPositive _ _ _ (rateBounds fits ch) _
  · exact massByPositive _ _ _ (rateBounds fits ch) _

theorem declinedTotal (p : Proposal V) :
    ∑ z, declined c fits s ch p z = 1 := by
  unfold declined
  split <;> exact massByTotal _ _ _

private theorem acceptedPositive (p : Proposal V) (z : Finset V) :
    0 ≤ accepted s p z := by
  unfold accepted
  split <;> exact massByPositive _ _ _ (fun _ => SituatedSplitRow.freshBounds _ _) _

private theorem acceptedTotal (p : Proposal V) : ∑ z, accepted s p z = 1 := by
  unfold accepted
  split <;> exact massByTotal _ _ _

def success : Candidate V → ℝ
  | .inl id => (ch.question id).val
  | .inr p => approval p

theorem successBounds (k : Candidate V) : 0 ≤ success fits ch k ∧ success fits ch k ≤ 1 := by
  cases k with
  | inl id => exact (ch.question id).property
  | inr p => exact SituatedSplitRow.approvalBounds p

def candidateMass : Candidate V → Finset V → ℝ
  | .inl id => SituatedTypingChoice.Forecast.mix (ch.question id).val ∅ (s.mission.wantOf id)
  | .inr p => fun z => approval p * accepted s p z + (1 - approval p) * declined c fits s ch p z

theorem candidatePositive (k : Candidate V) (z : Finset V) :
    0 ≤ candidateMass c fits s ch k z := by
  cases k with
  | inl id =>
    have h := (ch.question id).property
    simp only [candidateMass, SituatedTypingChoice.Forecast.mix]
    split <;> split <;> linarith
  | inr p =>
    exact add_nonneg
      (mul_nonneg (SituatedSplitRow.approvalBounds p).1 (acceptedPositive s p z))
      (mul_nonneg (sub_nonneg.mpr (SituatedSplitRow.approvalBounds p).2)
        (declinedPositive c fits s ch p z))

theorem candidateTotal (k : Candidate V) : ∑ z, candidateMass c fits s ch k z = 1 := by
  cases k with
  | inl id =>
    simp [candidateMass,SituatedTypingChoice.Forecast.mix,Finset.sum_add_distrib]
  | inr p =>
    simp only [candidateMass,Finset.sum_add_distrib,← Finset.mul_sum,
      acceptedTotal,declinedTotal,mul_one]
    ring

def branch (rows : Finset String) (entries : Finset (SituatedFitRow.Entry fits rs))
    (ks yes : Finset (Candidate V)) (x : Finset V) :=
  let t := installAll s yes.toList
  massBy (Sum.elim (fun i => if i ∈ freshWork yes then partRate s yes i else rate fits ch i)
      (fun i => (entryChance fits ch rs i).val))
    ((work rows ks yes).image Sum.inl ∪ entries.image Sum.inr)
    (fun u => result s t (u.biUnion fun k => Sum.elim (fun i => {i}) (fun _ => ∅) k)
      (grants fits rs s yes (u.biUnion fun k => Sum.elim (fun _ => ∅) (fun j => {j}) k)) x)

def joint (rows : Finset String) (entries : Finset (SituatedFitRow.Entry fits rs))
    (ks : Finset (Candidate V)) (x z : Finset V) :=
  ∑ yes ∈ ks.powerset, weight (success fits ch) ks yes * branch fits s ch rs rows entries ks yes x z

theorem jointPositive (rows : Finset String) (entries : Finset (SituatedFitRow.Entry fits rs))
    (ks : Finset (Candidate V)) (x z : Finset V) :
    0 ≤ joint fits s ch rs rows entries ks x z := by
  refine Finset.sum_nonneg fun yes _ => mul_nonneg (SituatedHandOver.nonnegative _ _ (successBounds fits ch) _) ?_
  apply massByPositive
  rintro (i|i)
  · simp only [Sum.elim_inl]
    split
    · exact SituatedSplitRow.partBounds _ _ _
    · exact rateBounds fits ch _
  · exact (entryChance fits ch rs i).property

theorem jointTotal (rows : Finset String) (entries : Finset (SituatedFitRow.Entry fits rs))
    (ks : Finset (Candidate V)) (x : Finset V) :
    ∑ z, joint fits s ch rs rows entries ks x z = 1 := by
  unfold joint
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,branch,massByTotal,mul_one]
  exact SituatedHandOver.total _ _

variable (ps : Finset (Candidate V))
open SituatedSplitRow (active project rowId simple choices)

def splitPrediction : EndPrediction V (SituatedSplitRow.Entry fits rs ps) Empty where
  mass d x z :=
    let a := active fits rs ps d
    let b := project fits rs ps d
    let m := ordinary fits s ch rs (attempts c fits s ch \ a.image (fun i => rowId i.val))
    if a = ∅ ∨ d.phase ≠ .justHanded then m.mass b x z else
    if ¬simple s (choices fits rs ps d) then
      joint fits s ch rs (attempts c fits s ch) b.squares (choices fits rs ps d) x z else
      ∑ y : ↥a → Finset V, (∏ i, candidateMass c fits s ch i.val.val (y i)) *
        m.mass b (x ∪ Finset.univ.biUnion y) z
  nonneg d x z := by
    dsimp only
    split
    · exact EndPrediction.nonneg _ _ _ _
    · split
      · exact jointPositive _ _ _ _ _ _ _ _ _
      exact Finset.sum_nonneg fun y _ =>
        mul_nonneg (Finset.prod_nonneg fun i _ => candidatePositive c fits s ch _ _) (EndPrediction.nonneg _ _ _ _)
  rowsum d x := by
    dsimp only
    split
    · exact EndPrediction.rowsum _ _ _
    · split
      · exact jointTotal _ _ _ _ _ _ _ _
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,EndPrediction.rowsum,mul_one]
      rw [← Fintype.prod_sum (fun (i : ↥(active fits rs ps d)) z => candidateMass c fits s ch i.val.val z)]
      simp [candidateTotal]

end Split

variable {T : ℕ} (ht : 2 ≤ T)

def ordinaryTrial :
    SituatedFitRow.ModelTrial V (SituatedMissionTrial.I fits) T ⊕
      SituatedFitRow.ModelTrial V (SituatedFitRow.Entry fits rs) T :=
  if rs = ∅ then .inl (readTrial ch.review (SituatedMissionTrial.trial c fits s (named c fits s ch) ht))
  else .inr (readTrial ch.review
    (SituatedFitRow.buildTrial s (ordinary fits s ch rs (attempts c fits s ch))
      (SituatedFitRow.allowed c fits s rs) ht))

def winners :=
  let ch := onSave fits s ch
  let rs := SituatedFitRow.requests c s
  let extra := SituatedNextMove.extra c s
  if extra = [] then
    SituatedNextMove.winnersFor fits s ht rs (ordinaryTrial c fits s ch rs ht)
  else
    (SituatedNextMove.tied s ht
      (readTrial ch.review
        (SituatedFitRow.buildTrial s (splitPrediction c fits s ch rs extra.toFinset)
          (SituatedSplitRow.allowed c s fits rs extra.toFinset) ht))).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction fits rs extra.toFinset))

def holeScore (a : Action) :=
  let t := s.current.getD LifecyclePreferenceTable.startReadout
  match a with
  | .attemptFill id => LifecycleCostLearning.score t.costs .attemptFill (ch.fill id) .attempt t.preference
  | _ => LifecycleCostLearning.score t.costs .stop provisional.adequacy .returnToOperator t.preference

def holeTies :=
  let ch := onSave fits s ch
  let menu := SituatedNextMove.holeMenu c s
  (Finset.univ.filter fun a : ↥menu => ∀ b : ↥menu,
    holeScore fits s ch a.val ≤ holeScore fits s ch b.val).image Subtype.val

def handOver : Action :=
  let a := (SituatedNextMove.first (SituatedNextMove.ordered c s) (holeTies c fits s ch)).getD .stop
  if a = .stop then (SituatedNextMove.first (SituatedNextMove.ordered c s)
    (SituatedNextMove.writes c s)).getD .stop else a

def choose : Action :=
  let work := (winners c fits s ch ht).biUnion fun u =>
    match u with | none => ∅ | some a => {a}
  if delivered s then .done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s) work).getD (handOver c fits s ch)

/-- A nonempty split menu reads the supplied probabilities in its own
trial, including the review likelihood, before selecting tied moves. -/
theorem reads (h : SituatedNextMove.extra c s ≠ []) :
    let used := onSave fits s ch
    let rs := SituatedFitRow.requests c s
    let ps := (SituatedNextMove.extra c s).toFinset
    winners c fits s ch ht =
      (SituatedNextMove.tied s ht
        (readTrial used.review (SituatedFitRow.buildTrial s
          (splitPrediction c fits s used rs ps) (SituatedSplitRow.allowed c s fits rs ps) ht))).image
        (SituatedNextMove.translate (SituatedNextMove.extendedAction fits rs ps)) := by
  exact if_neg h

private theorem attemptsToday :
    attempts c fits s (today fits s) = SituatedHandOver.attempts c s := rfl

private theorem rateToday :
    rate fits (today fits s) = SituatedHandOver.rate s := rfl

private theorem entryToday (rs : Finset String) :
    (fun i => (entryChance fits (today fits s) rs i).val) = SituatedSplitRow.q s fits rs := by
  funext i
  cases i <;> rfl

omit [DecidableEq V] in
private theorem predictionExt {A : Type} {x y : EndPrediction V A Empty}
    (h : x.mass = y.mass) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem ordinaryToday (rs rows : Finset String) :
    ordinary fits s (today fits s) rs rows = SituatedSplitRow.ordinary s fits rs rows := by
  apply predictionExt
  funext d x z
  simp only [ordinary,SituatedSplitRow.ordinary,SituatedHandOver.predict,entryToday,rateToday]

private theorem candidateToday :
    candidateMass c fits s (today fits s) = SituatedSplitRow.chanceFor c s := by
  funext k
  cases k <;> rfl

private theorem successToday : success fits (today fits s) = SituatedSplitRow.success (V := V) := by
  funext k
  cases k <;> rfl

private theorem branchToday (rs rows : Finset String) (entries : Finset (SituatedFitRow.Entry fits rs))
    (ks yes : Finset (SituatedSplitRow.Candidate V)) (x : Finset V) :
    branch fits s (today fits s) rs rows entries ks yes x =
      SituatedSplitRow.branch fits rs s rows entries ks yes x := by
  unfold branch SituatedSplitRow.branch
  rw [entryToday,rateToday]

private theorem jointToday (rs rows : Finset String) (entries : Finset (SituatedFitRow.Entry fits rs))
    (ks : Finset (SituatedSplitRow.Candidate V)) (x z : Finset V) :
    joint fits s (today fits s) rs rows entries ks x z =
      SituatedSplitRow.joint fits rs s rows entries ks x z := by
  simp only [joint,SituatedSplitRow.joint,branchToday,successToday]

set_option maxHeartbeats 1200000 in
theorem ordinaryTrialToday (rs : Finset String) :
    ordinaryTrial c fits s (today fits s) rs ht = SituatedFitRow.trialFor c fits s rs ht := by
  by_cases h : rs = ∅
  · simp only [ordinaryTrial,SituatedFitRow.trialFor,if_pos h]
    rfl
  · simp only [ordinaryTrial,SituatedFitRow.trialFor,if_neg h,SituatedFitRow.expanded,
      today,readTrial]
    change Sum.inr (SituatedFitRow.buildTrial s
      (ordinary fits s (today fits s) rs (attempts c fits s (today fits s))) _ ht) = _
    rw [attemptsToday,ordinaryToday,SituatedSplitRow.unchanged]

theorem splitPredictionToday (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate V)) :
    splitPrediction c fits s (today fits s) rs ps = SituatedSplitRow.prediction c s fits rs ps := by
  apply predictionExt
  funext d x z
  simp only [splitPrediction,SituatedSplitRow.prediction,attemptsToday,
    SituatedSplitRow.remaining,SituatedSplitRow.retain,ordinaryToday,candidateToday,jointToday]

theorem asToday (hand : SituatedFitRow.InHand c fits s) :
    winners c fits s (today fits s) ht = SituatedNextMove.winners c fits s ht hand ∧
    holeTies c fits s (today fits s) = SituatedNextMove.holeTies c s ∧
    handOver c fits s (today fits s) = SituatedNextMove.handOver c s ∧
    choose c fits s (today fits s) ht = SituatedNextMove.choose c fits s ht hand := by
  have w : winners c fits s (today fits s) ht = SituatedNextMove.winners c fits s ht hand := by
    by_cases e : SituatedNextMove.extra c s = []
    · simp only [winners,onSave_today,e,if_true,ordinaryTrialToday]
      exact (SituatedNextMove.ordinaryTrial c fits s ht hand e).symm
    · rw [reads c fits s (today fits s) ht e,SituatedNextMove.winners,if_neg e]
      rw [onSave_today]
      change (SituatedNextMove.tied s ht
        (SituatedFitRow.buildTrial s (splitPrediction c fits s (today fits s)
          (SituatedFitRow.requests c s) (SituatedNextMove.extra c s).toFinset) _ ht)).image _ = _
      simp only [splitPredictionToday,SituatedSplitRow.trial]
  have t : holeTies c fits s (today fits s) = SituatedNextMove.holeTies c s := by
    unfold holeTies
    rw [onSave_today]
    rfl
  have h : handOver c fits s (today fits s) = SituatedNextMove.handOver c s := by
    rw [handOver,t,SituatedNextMove.handOver]
  refine ⟨w,t,h,?_⟩
  simp only [choose,w,h,SituatedNextMove.choose,SituatedNextMove.additions]
  rfl

theorem congr (x y : Chances fits)
    (request : ∀ i ∈ s.mission.rows.map (·.hole.id), x.request i = y.request i)
    (typing : ∀ i, x.typing i = y.typing i)
    (fill : ∀ i ∈ s.mission.rows.map (·.hole.id), x.fill i = y.fill i)
    (question : ∀ i ∈ s.mission.rows.map (·.hole.id), x.question i = y.question i)
    (review : x.review = y.review) : choose c fits s x ht = choose c fits s y ht := by
  have eq := onSave_congr fits s x y request typing fill question review
  unfold choose winners handOver holeTies
  rw [eq]


namespace QuotedExample

open WholeClick.SplitExample (picks askOne divideOne pickOK asking predictionAfter)
open WholeClick.SplitExample.Quoted (onList view narrowPattern firstNote onlyFit canDivide)
open LifecycleSplit.Example.Refusal (parent)

private abbrev cat : Catalogue Bool := []
private abbrev four : 2 ≤ 4 := by decide
private abbrev facts := onlyFit onList [narrowPattern] (by rw [firstNote]) (.inl rfl)
private theorem rows : onList.mission.rows = [parent] := by rw [firstNote]; rfl
private theorem free : SituatedHandOver.free onList := by
  simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]
private theorem extra : SituatedNextMove.extra view onList = [Sum.inl narrowPattern.rowId] := by
  rw [SituatedNextMove.extra,rows]
  simp only [List.flatMap_cons,if_pos canDivide,List.flatMap_nil,List.append_nil]; rfl

private theorem requested : SituatedFitRow.requests view onList = {narrowPattern.rowId} :=
  facts.2.2.2.2.2.1

theorem near :
    winners view cat onList (today cat onList) four =
      {some (.fitRow "initial"), some (.askSplit "initial")} := by
  let hand := SituatedMove.inHand view onList [narrowPattern] cat facts.2.2.2.1
  rw [(asToday view cat onList four hand).1]
  have fresh : SituatedSplitRow.typingChance onList narrowPattern.rowId = SituatedHandOver.added := by
    change SituatedSplitRow.typingChance onList "initial" = _
    rw [facts.2.2.2.2.2.2.1]
    norm_num [SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]
  have tied := asking view onList narrowPattern facts.2.2.2.2.1 free fresh facts.2.2.1
  rw [SituatedNextMove.winners,if_neg (by simp [extra])]
  unfold SituatedSplitRow.trial
  let take := fun (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate Bool)) =>
    (SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList
      (SituatedSplitRow.prediction view onList cat rs ps)
      (SituatedSplitRow.allowed view onList cat rs ps) four)).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction cat rs ps))
  change take (SituatedFitRow.requests view onList) (SituatedNextMove.extra view onList).toFinset = _
  rw [requested,extra]
  rw [show [Sum.inl narrowPattern.rowId].toFinset =
    ({Sum.inl narrowPattern.rowId} : Finset (SituatedSplitRow.Candidate Bool)) by simp]
  change (SituatedNextMove.tied onList four
    (SituatedFitRow.buildTrial onList (WholeClick.SplitExample.pickDist view onList narrowPattern)
      (pickOK view onList narrowPattern) four)).image _ = _
  rw [tied,Finset.image_insert,Finset.image_singleton]
  rfl


open DarkTower.AIF.CascadeBuild
open SituatedNoReturn (B preserves visibleCost)
open SituatedSplitRow (Candidate)
open WholeClick.SplitExample (two oneRowOnly tiedAt endCost)

private def lesser : Chances cat :=
  { today cat onList with request := fun _ => ⟨0, by norm_num⟩ }
private abbrev reduced := onSave cat onList lesser
private abbrev lowered :=
  splitPrediction view cat onList reduced {narrowPattern.rowId} {Sum.inl narrowPattern.rowId}

private theorem stillFill : reduced.fill = (today cat onList).fill := by
  funext i
  simp [onSave,lesser]

private theorem noAttempts : attempts view cat onList reduced = ∅ := by
  rw [attempts,stillFill]
  exact facts.2.2.2.2.1

private theorem pickIdle
    (d : B (picks narrowPattern)) (y z : Finset Bool)
    (hp : d.phase ≠ .justHanded ∨ d.squares = ∅) :
    (lowered).mass d y z = if z = y then 1 else 0 := by
  rcases hp with a|a
  · simp [lowered,splitPrediction,ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,a]
  · simp [lowered,splitPrediction,ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,SituatedSplitRow.active,noAttempts,a,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.contextFree _ _ free]

private theorem pickPos (d : B (picks narrowPattern)) (y z : Finset Bool)
    (hp : 0 < lowered.mass d y z) : y ⊆ z := by
  let ps : Finset (Candidate Bool) := {Sum.inl narrowPattern.rowId}
  have simple : SituatedSplitRow.simple onList (SituatedSplitRow.choices cat {narrowPattern.rowId} ps d) := by
    refine ⟨free, ?_⟩
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    have e := Finset.mem_singleton.mp i.property
    rw [e]
    trivial
  simp only [lowered,splitPrediction,noAttempts,Finset.empty_sdiff] at hp
  split at hp
  · exact preserves _ _ _ _ _ _ _ _ _ _ hp
  · by_contra bad
    apply lt_irrefl (0:ℝ)
    apply hp.trans_le
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro gains _
    have zero :
        (ordinary cat onList reduced {narrowPattern.rowId} ∅).mass
          (SituatedSplitRow.project cat {narrowPattern.rowId} ps d) (y ∪ Finset.univ.biUnion gains) z = 0 := by
      apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
      apply le_of_not_gt
      intro hit
      exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
    rw [zero,mul_zero]

private theorem ordinaryDist
    (k : SituatedFitRow.Entry cat {narrowPattern.rowId}) (z : Finset Bool) :
    predictionAfter (lowered) (.inl k) z =
    SituatedTypingChoice.Forecast.mix
      ((entryChance cat reduced {narrowPattern.rowId} k).val) ∅
      (SituatedFitRow.yields cat onList {narrowPattern.rowId} k) z := by
  simp [predictionAfter,lowered,splitPrediction,SituatedSplitRow.active,
    ordinary,SituatedSplitRow.project,
    SituatedHandOver.predict,SituatedHandOver.units,CascadeBuild.step,start,noAttempts,SituatedHandOver.contextFree _ _ free]
  rw [show ({x : SituatedFitRow.Entry cat {narrowPattern.rowId} | x = k} : Finset _) = {k} by ext; simp]
  rw [Finset.image_singleton,SituatedHandOver.one]
  rfl

private theorem splitDist (z : Finset Bool) :
    predictionAfter (lowered) (divideOne narrowPattern) z =
      candidateMass view cat onList reduced (.inl narrowPattern.rowId) z := by
  simp [predictionAfter,lowered,splitPrediction,SituatedSplitRow.active,
    ordinary,SituatedSplitRow.project,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    divideOne,CascadeBuild.step,start,noAttempts,SituatedHandOver.contextFree _ _ free,SituatedSplitRow.simple,free,SituatedSplitRow.choices,SituatedSplitRow.active]
  have eq : (default : ↥({Sum.inl narrowPattern.rowId} : Finset (Candidate Bool))) =
      ⟨.inl narrowPattern.rowId,by simp⟩ := Subsingleton.elim _ _
  rw [if_pos eq]
  let ix := ({i ∈ ({Sum.inl narrowPattern.rowId} : Finset (Candidate Bool)).attach | Sum.inr i ∈
      ({divideOne narrowPattern} : Finset (picks narrowPattern))})
  have one (i j : ↥ix) : i = j := by
    apply Subtype.ext
    apply Subsingleton.elim
  let k : ↥ix := ⟨⟨.inl narrowPattern.rowId,by simp⟩,by simp [ix,divideOne]⟩
  have union (x : ↥ix → Finset Bool) (i : ↥ix) : Finset.univ.biUnion x = x i := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => (one j i) ▸ h,fun h => ⟨i,h⟩⟩
  rw [Finset.sum_eq_single (fun _ => z)]
  · have u : Finset.univ.biUnion (fun _ : ↥ix => z) = z := union _ k
    split
    case isFalse h => exact (h u.symm).elim
    change (∏ x : ↥ix, candidateMass view cat onList reduced x.val.val z) = _
    rw [Finset.prod_eq_single k]
    · intro i _ h; exact (h (one i k)).elim
    · simp
  · intro x _ ne
    have neq : z ≠ Finset.univ.biUnion x := by
      intro h
      apply ne
      funext i
      exact (union x i).symm.trans h.symm
    split
    · rename_i h; exact (neq h).elim
    · rfl
  · simp

private theorem loweredCost :
    endCost (SituatedMissionTrial.wanted onList) (predictionAfter lowered (divideOne narrowPattern)) <
      endCost (SituatedMissionTrial.wanted onList) (predictionAfter lowered (askOne narrowPattern)) := by
  have wanted := facts.2.2.2.2.2.2.2
  have goal : onList.mission.wantOf "initial" = {true} := by rw [firstNote]; rfl
  have here : narrowPattern.rowId ∈ onList.mission.rows.map (·.hole.id) := by
    rw [rows]; decide
  have zero (z : Finset Bool) :
      predictionAfter lowered (askOne narrowPattern) z = if z = ∅ then 1 else 0 := by
    rw [askOne,ordinaryDist]
    simp only [entryChance,Sum.elim_inr,reduced,onSave,if_pos here,lesser,
      Subtype.coe_mk,SituatedTypingChoice.Forecast.mix,sub_zero,ite_self,add_zero]
  have quarter (z : Finset Bool) :
      predictionAfter lowered (divideOne narrowPattern) z =
        SituatedTypingChoice.Forecast.mix (1/4) ∅ {true} z := by
    rw [splitDist]
    change SituatedTypingChoice.Forecast.mix (reduced.question narrowPattern.rowId).val ∅
      (onList.mission.wantOf "initial") z = _
    have q : (reduced.question narrowPattern.rowId).val = (1/4 : ℝ) := by
      change SituatedHandOver.added = _
      exact SituatedTypingChoice.Forecast.fresh
    rw [q,goal]
  rw [wanted]
  have all : (Finset.univ : Finset (Finset Bool)) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost visibleCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_pair (by decide +kernel)]
  simp only [zero,quarter]
  norm_num [SituatedTypingChoice.Forecast.mix,factWeight,factBase,
    show (∅ : Finset Bool) ≠ {true} by decide,
    show ({true} : Finset Bool) ≠ ∅ by decide,
    show ({false} : Finset Bool) ≠ ∅ by decide,
    show ({false} : Finset Bool) ≠ {true} by decide,
    show ({true,false} : Finset Bool) ≠ ∅ by decide,
    show ({true,false} : Finset Bool) ≠ {true} by decide]
  have a : Real.log (3/4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have b : Real.log (1/12) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

theorem changes :
    winners view cat onList lesser four = {some (.askSplit "initial")} := by
  let g := pickOK view onList narrowPattern
  let i := divideOne narrowPattern
  have empty : g ∅ ∅ := by simp [g,pickOK,SituatedSplitRow.allowed]
  have one (k : picks narrowPattern) : g {k} ∅ := by
    rcases two narrowPattern k with rfl|rfl
    · simp [g,pickOK,SituatedSplitRow.allowed,askOne]
    · simp [g,pickOK,SituatedSplitRow.allowed,divideOne,SituatedSplitRow.readyEntry]
  have cmp (k : picks narrowPattern) := tiedAt lowered pickIdle onList g empty one
    (oneRowOnly view onList narrowPattern) pickPos facts.2.2.1 k
  have noHand := SituatedNoReturn.comparison four onList g lowered i empty (one _)
    (SituatedNoReturn.ScoreOrder four onList g lowered pickIdle pickPos i)
  have tied : SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList lowered g four) =
      {.addSquare i} := by
    ext a
    cases a with
    | handOver => simpa using noHand
    | addJoining e => exact e.elim
    | addSquare k =>
      rcases two narrowPattern k with e|e
      · subst k
        have no : .addSquare (askOne narrowPattern) ∉
            SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList lowered g four) :=
          fun h => (not_le_of_gt loweredCost) ((cmp _).mp h i)
        have ne : askOne narrowPattern ≠ i := by unfold i askOne divideOne; simp
        exact iff_of_false no (fun h => ne (Move.addSquare.inj (Finset.mem_singleton.mp h)))
      · subst k
        have yes := (cmp i).mpr (fun j => by
          rcases two narrowPattern j with e|e
          · rw [e]; exact loweredCost.le
          · rw [e])
        exact iff_of_true yes (Finset.mem_singleton_self _)
  rw [reads view cat onList lesser four (by simp [extra])]
  rw [requested,extra]
  rw [show [Sum.inl narrowPattern.rowId].toFinset =
    ({Sum.inl narrowPattern.rowId} : Finset (SituatedSplitRow.Candidate Bool)) by simp]
  change (SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList lowered g four)).image _ = _
  rw [tied,Finset.image_singleton]
  rfl

end QuotedExample

end
end DarkTower.WarMachine.SituatedChancesChoice
