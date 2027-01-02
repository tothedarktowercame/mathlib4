import DarkTower.WarMachine.SituatedNextMove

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

/-- The selected catalogue determines the indices of its named readings. -/
abbrev Source (V : Type) [Fintype V] [DecidableEq V] :=
  (fits : Catalogue V) → Chances fits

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

def splitPrediction (hide : Option (Finset (SituatedFitRow.Entry fits rs) → Finset String) := none) :
    EndPrediction V (SituatedSplitRow.Entry fits rs ps) Empty where
  mass d x z :=
    let a := active fits rs ps d
    let b := project fits rs ps d
    let m := ordinary fits s ch rs
      (SituatedSplitRow.retain (attempts c fits s ch \ a.image (fun i => rowId i.val)) hide b.squares)
    if a = ∅ ∨ d.phase ≠ .justHanded then m.mass b x z else
    if ¬simple s (choices fits rs ps d) then
      joint fits s ch rs (SituatedSplitRow.retain (attempts c fits s ch) hide b.squares)
        b.squares (choices fits rs ps d) x z else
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

def namedTrial :=
  readTrial ch.review (SituatedMissionTrial.trial c fits s (named c fits s ch) ht)

def requestedTrial :=
  readTrial ch.review
    (SituatedFitRow.buildTrial s (ordinary fits s ch rs (attempts c fits s ch))
      (SituatedFitRow.allowed c fits s rs) ht)

def extendedTrial (ps : Finset (SituatedSplitRow.Candidate V))
    (hide : Option (Finset (SituatedFitRow.Entry fits rs) → Finset String) := none) :=
  readTrial ch.review (SituatedFitRow.buildTrial s (splitPrediction c fits s ch rs ps hide)
    (SituatedSplitRow.allowed c s fits rs ps) ht)

def ordinaryTrial :
    SituatedFitRow.ModelTrial V (SituatedMissionTrial.I fits) T ⊕
      SituatedFitRow.ModelTrial V (SituatedFitRow.Entry fits rs) T :=
  if rs = ∅ then .inl (namedTrial c fits s ch ht)
  else .inr (requestedTrial c fits s ch rs ht)

def winners :=
  let ch := onSave fits s ch
  let rs := SituatedFitRow.requests c s
  let extra := SituatedNextMove.extra c s
  if extra = [] then
    SituatedNextMove.winnersFor fits s ht rs (ordinaryTrial c fits s ch rs ht)
  else
    (SituatedNextMove.tied s ht
      (extendedTrial c fits s ch rs ht extra.toFinset)).image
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

def additions (best : Finset (Option Action)) : Finset Action :=
  best.biUnion fun u => match u with | none => ∅ | some a => {a}

def chooseFrom (best : Finset (Option Action)) (fallback : Action) : Action :=
  if delivered s then .done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s) (additions best)).getD fallback

def choose : Action :=
  if delivered s then .done else
    chooseFrom c s (winners c fits s ch ht) (handOver c fits s ch)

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
theorem predictionExt {A : Type} {x y : EndPrediction V A Empty}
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

theorem namedTrialToday :
    namedTrial c fits s (today fits s) ht =
      SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht := rfl

theorem requestedTrialToday (rs : Finset String) :
    requestedTrial c fits s (today fits s) rs ht = SituatedFitRow.expanded c fits s rs ht := by
  simp only [requestedTrial,SituatedFitRow.expanded,today,readTrial]
  change SituatedFitRow.buildTrial s
    (ordinary fits s (today fits s) rs (attempts c fits s (today fits s))) _ ht = _
  rw [attemptsToday,ordinaryToday,SituatedSplitRow.unchanged]

theorem ordinaryTrialToday (rs : Finset String) :
    ordinaryTrial c fits s (today fits s) rs ht = SituatedFitRow.trialFor c fits s rs ht := by
  simp only [ordinaryTrial,SituatedFitRow.trialFor,namedTrialToday,requestedTrialToday]

theorem splitPredictionTodayWith (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate V))
    (hide : Option (Finset (SituatedFitRow.Entry fits rs) → Finset String)) :
    splitPrediction c fits s (today fits s) rs ps hide = SituatedSplitRow.prediction c s fits rs ps hide := by
  apply predictionExt
  funext d x z
  simp only [splitPrediction,SituatedSplitRow.prediction,attemptsToday,
    SituatedSplitRow.remaining,ordinaryToday,candidateToday,jointToday]

theorem splitPredictionToday (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate V)) :
    splitPrediction c fits s (today fits s) rs ps = SituatedSplitRow.prediction c s fits rs ps :=
  splitPredictionTodayWith c fits s rs ps none

theorem extendedTrialToday (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate V))
    (hide : Option (Finset (SituatedFitRow.Entry fits rs) → Finset String) := none) :
    extendedTrial c fits s (today fits s) rs ht ps hide =
      SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs ps hide)
        (SituatedSplitRow.allowed c s fits rs ps) ht := by
  simp only [extendedTrial, splitPredictionTodayWith]
  rfl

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
  by_cases done : delivered s = true
  · simp [choose,SituatedNextMove.choose,done]
  · simp only [choose,chooseFrom,additions,w,h,SituatedNextMove.choose,SituatedNextMove.additions,
      if_neg done]
    all_goals rfl

theorem congr (x y : Chances fits)
    (request : ∀ i ∈ s.mission.rows.map (·.hole.id), x.request i = y.request i)
    (typing : ∀ i, x.typing i = y.typing i)
    (fill : ∀ i ∈ s.mission.rows.map (·.hole.id), x.fill i = y.fill i)
    (question : ∀ i ∈ s.mission.rows.map (·.hole.id), x.question i = y.question i)
    (review : x.review = y.review) : choose c fits s x ht = choose c fits s y ht := by
  have eq := onSave_congr fits s x y request typing fill question review
  unfold choose winners handOver holeTies
  rw [eq]

end
end DarkTower.WarMachine.SituatedChancesChoice
