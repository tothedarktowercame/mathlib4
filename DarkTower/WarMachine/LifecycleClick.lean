import DarkTower.WarMachine.LifecycleFirstFit

/-!
One click on a chosen mission. Each eligible work action gets the direct
lifecycle trial's forecast at its own prior. Handover here is a fill attempt.
Typing uses LifecycleFirstFit.write for a cited, eligible index on the
chosen hole. The verdict supplies the text, interpretation and receipt. A rejected
receipt is retained without changing the mission. Completion concerns rows,
with no change to the roster flag or inference about benefit realisation.
-/
namespace DarkTower.WarMachine.LifecycleClick
open DarkTower.AIF PolicyRollout PolicyHorizon
open LifecycleStart LifecycleHole LifecycleHoleRows LifecycleHoleWork LifecycleTurn
open LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (Defaults base obs typeG stopG)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue Index EligibleIndex)
open LifecyclePatternInput (FittedPattern)
noncomputable section
open scoped Classical

inductive Action where
  | typeHole (i : String)
  | attemptFill (i : String)
  | stop
  | done
  deriving DecidableEq

inductive Verdict where
  | typing (text : String) (cat : Catalogue Unit) (i : Index cat)
      (readThen : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict)
  | fill (statement : HoleStatement) (o : HoleObservation)
  | nothing

inductive Entry where
  | typing (b : TypingBreadcrumb)
  | fill (statement : HoleStatement) (o : HoleObservation) (prior posterior : ℚ)
  | rejected (a : Action) (v : Verdict)

structure Saved where
  mission : State
  trail : List Entry

def judgments (trail : List Entry) : List TypingBreadcrumb :=
  trail.filterMap fun
    | .typing b => some b
    | _ => none

def typingBelief (s : Saved) (i : String) : ℚ :=
  (s.trail.reverse.findSome? fun
    | .typing b => if b.before.id = i then some b.posteriorAdequate else none
    | _ => none).getD provisional.adequacy

def resume (x : StartInput) (saved : Option Saved) : Saved :=
  saved.getD ⟨LifecycleStart.initial none x, []⟩

def delivered (s : Saved) : Bool :=
  s.mission.rows.all fun r => decide (r.scope = .inScope → ∃ q, r.hole.typing = .filled q)

/-- Unit is the shared goal. Credit a fact only when every row owing it is filled. -/
def finish (s : Saved) : Finset Unit :=
  Finset.univ.filter fun v => ∀ r ∈ s.mission.rows, r.scope = .inScope →
    v ∈ s.mission.wantOf r.hole.id → ∃ q, r.hole.typing = .filled q

theorem agrees (s : Saved) (h : ∀ r ∈ s.mission.rows, r.scope = .inScope →
    (s.mission.wantOf r.hole.id).Nonempty) :
    delivered s = true ↔ LifecyclePlanBoundary.report (fun _ : Unit => s.mission) ()
      (finish s) = .delivered := by
  simp [delivered, LifecyclePlanBoundary.report, LifecyclePlanBoundary.missing, finish,
    Finset.subset_iff, Finset.eq_empty_iff_forall_notMem]
  grind [Finset.Nonempty]

/-- A saved row without a scalar gets the same prior as a fresh row. -/
def canFill (rs : List Row) (r : Row) (i : String) : Prop :=
  Available rs r ∧ r.hole.resolver ≠ .operator ∧ i = r.hole.id ∧ ∃ q, r.hole.typing = .typed q

def actions (s : Saved) : Finset Action :=
  insert .stop (s.mission.rows.flatMap fun r =>
    (if CanWork s.mission.rows r (.typeHole r.hole.id "") then [Action.typeHole r.hole.id] else []) ++
    (if canFill s.mission.rows r r.hole.id then [Action.attemptFill r.hole.id] else [])).toFinset

abbrev Work (s : Saved) := ↥(actions s)
def idle (s : Saved) : Work s := ⟨.stop, by simp [actions]⟩

def prior (s : Saved) : Action → ℚ
  | .attemptFill i => ((s.mission.rows.find? (fun r => r.hole.id == i)).bind Row.belief).getD provisional.adequacy
  | _ => provisional.adequacy

def direct (b : ℚ) :=
  base { provisional with
    adequacy := max 0 (min 1 b)
    lo := le_max_left _ _
    hi := max_le zero_le_one (min_le_left _ _) }

def channel : Action → SliceAction
  | .typeHole _ | .attemptFill _ => .attempt
  | _ => .returnToOperator

def forecast (s : Saved) (a : Work s) :=
  rolloutState (direct (prior s a.val)).gen.model (fun _ => channel a.val) 1

def trial (s : Saved) : Trial SliceState SliceObservation (Work s) 1 :=
  let t := base provisional
  let m := t.gen.model
  { gen := ⟨{ B := fun a _ => forecast s a
              B_nonneg := fun _ _ => rolloutState_nonneg _ _ _
              B_rowsum := fun _ _ => rolloutState_sum _ _ _
              A := m.A, A_nonneg := m.A_nonneg, A_colsum := m.A_colsum
              q₀ := m.q₀, q₀_nonneg := m.q₀_nonneg, q₀_sum := m.q₀_sum },
            t.gen.C, Habit.uniform _⟩
    betaPrior := t.betaPrior
    horizon_pos := t.horizon_pos }

def G (s : Saved) (a : Work s) := (trial s).expectedFreeEnergy obs (fun _ => a) 0

theorem directG (s : Saved) (a : Work s) :
    G s a = (direct (prior s a.val)).expectedFreeEnergy obs (fun _ => channel a.val) 0 := by
  let d := provisional.cost
  have hb (b : ℚ) : (direct b).beliefUnder obs (fun _ => channel a.val) 0 =
      some (initialBeliefAsBelief (direct b).gen.model) := by
    rw [Trial.beliefUnder_zero _ _ _ attemptPolicy]
    exact step_zero_belief_eq_initial provisional.instrument d.mass d.mass d.nonneg d.sum_one d.nonneg d.sum_one (max 0 (min 1 b))
      (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) provisional.preference .low (by norm_num [d, provisional, LifecycleHoleAttemptCost.lowPoint])
  have h : (trial s).beliefUnder obs (fun _ => a) 0 =
      some (initialBeliefAsBelief (trial s).gen.model) :=
    step_zero_belief_eq_initial provisional.instrument d.mass d.mass d.nonneg d.sum_one d.nonneg d.sum_one _
      provisional.lo provisional.hi provisional.preference .low (by norm_num [d, provisional, LifecycleHoleAttemptCost.lowPoint])
  unfold G Trial.expectedFreeEnergy
  rw [h, hb]
  simp [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, Trial.noveltyFrom,
    Trial.noveltyStep, trial, stepRisk, stepAmbiguity, predictedOutcome, rolloutState,
    policySeq, restOfPolicy, planningModel, rowEntropy, forecast, initialBeliefAsBelief,
    show (direct (prior s a.val)).gen.model.A = (base provisional).gen.model.A from rfl,
    show (direct (prior s a.val)).gen.C = (base provisional).gen.C from rfl,
    show (direct (prior s a.val)).novelty = fun _ _ => 0 from rfl]
  have total (c : ℝ) : (∑ z, c * (base provisional).gen.model.q₀ z) = c := by
    rw [← Finset.mul_sum, (base provisional).gen.model.q₀_sum, mul_one]
  simp only [total]

/-- With common initial F, uniform habit and precision one, minimise G.
A tie admits any minimiser. -/
theorem minimum (s : Saved) : ∃ a : Work s, ∀ b : Work s, G s a ≤ G s b := by
  letI : Nonempty (Work s) := ⟨idle s⟩
  obtain ⟨a, _, h⟩ := Finset.exists_min_image Finset.univ (G s) Finset.univ_nonempty
  exact ⟨a, fun b => h b (Finset.mem_univ _)⟩

def best (s : Saved) : Work s := (minimum s).choose

def choose (s : Saved) : Action := if delivered s then .done else (best s).val

theorem selected (s : Saved) :
    (trial s).Selects obs (trial s).betaPrior 0 Nat.one_pos (best s) := by
  intro u
  have mass (v : Work s) :
      (trial s).actionMass obs (trial s).betaPrior 0 Nat.one_pos v =
        (trial s).policyPosterior obs (trial s).betaPrior 0 (fun _ => v) := by
    rw [Trial.actionMass, Finset.sum_eq_single (fun _ => v)]
    · simp
    · intro p _ h
      exact if_neg fun e => h (by funext i; fin_cases i; exact e)
    · simp
  rw [mass, mass]
  unfold Trial.policyPosterior extendedPolicyPosterior
  apply ENNReal.div_le_div_right
  unfold extendedPolicyWeight
  apply mul_le_mul_right
  apply EReal.exp_monotone
  dsimp only
  rw [Trial.freeEnergy_zero _ _ _ (fun _ => best s)]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_le_add_left
  apply EReal.neg_le_neg_iff.mpr
  exact mul_le_mul_of_nonneg_left ((minimum s).choose_spec u)
    (EReal.coe_nonneg.mpr (PolicyPrecision.policyPrecision_pos _).le)

theorem chooses (s : Saved) (h : delivered s = false) (a : Work s)
    (lt : ∀ b : Work s, b ≠ a → G s a < G s b) : choose s = a.val := by
  have le : G s (best s) ≤ G s a :=
    (minimum s).choose_spec a
  have eq : best s = a := by_contra fun ne => (lt _ ne).not_ge le
  simp [choose, h, eq]

def update (b : ℚ) (v : ObservationValue) : ℚ :=
  let p := provisional.instrument.reliability.probability
  let k := if v = .passingWitness then p else 1 - p
  k * b / (k * b + (1 - k) * (1 - b))

theorem marginal (b : ℚ) (v : ObservationValue) :
    (update b v : ℝ) = bayesClaim provisional.instrument v b := by
  cases v <;> simp [update, bayesClaim, instrumentLikelihood, provisional, LifecycleTurn.Examples.instrument]

def writeFill (s : Saved) (r : Row) (e : Entry) : Saved :=
  ⟨{ s.mission with rows := s.mission.rows.map fun t => if t.hole.id = r.hole.id then r else t },
    s.trail ++ [e]⟩

def apply (s : Saved) (a : Action) (v : Verdict) : Saved :=
  let reject := { s with trail := s.trail ++ [.rejected a v] }
  let find := fun i => s.mission.rows.find? (fun r => r.hole.id == i)
  match a, v with
  | .typeHole id, .typing text cat i readThen receipt d =>
    if h : ∃ r, EligibleIndex text s.mission (judgments s.trail) cat i r ∧ r.hole.id = id then
      let result := LifecycleFirstFit.write h.choose_spec.1 readThen receipt d
      ⟨result.1, s.trail ++ result.2.map Entry.typing⟩
    else reject
  | .attemptFill i, .fill q o =>
    match find i with
    | none => reject
    | some r =>
      if canFill s.mission.rows r i ∧ r.hole.typing = .typed q ∧
          o.holeId = i ∧ JudgeIndependent o ∧ o.instrument = provisional.instrument then
        let b := r.belief.getD provisional.adequacy
        let next := update b o.value
        let hole := if o.value = .passingWitness then { r.hole with typing := .filled q } else r.hole
        writeFill s { r with hole, belief := some next } (.fill q o b next)
      else reject
  | .done, _ | .stop, .nothing => s
  | _, _ => reject

section Typing
variable {s : Saved} {text : String} {cat : Catalogue Unit} {i : Index cat} {r : Row}
  (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict)

theorem applyTyping (ok : EligibleIndex text s.mission (judgments s.trail) cat i r) :
    let result := LifecycleFirstFit.write ok reader receipt d
    apply s (.typeHole r.hole.id) (.typing text cat i reader receipt d) =
      ⟨result.1, s.trail ++ result.2.map Entry.typing⟩ := by
  let h : ∃ t, EligibleIndex text s.mission (judgments s.trail) cat i t ∧ t.hole.id = r.hole.id := ⟨r,ok,rfl⟩
  simp only [apply, dif_pos h]
  have same (t : Row) (e : EligibleIndex text s.mission (judgments s.trail) cat i t) (id : t.hole.id = r.hole.id) :
      LifecycleFirstFit.write e reader receipt d = LifecycleFirstFit.write ok reader receipt d := by
    have eq := ok.unique t e.listed id
    subst t
    rfl
  rw [same _ h.choose_spec.1 h.choose_spec.2]

theorem refusedTyping (id : String)
    (bad : ¬ ∃ t, EligibleIndex text s.mission (judgments s.trail) cat i t ∧ t.hole.id = id) :
    let v := Verdict.typing text cat i reader receipt d
    apply s (.typeHole id) v = {s with trail := s.trail ++ [.rejected (.typeHole id) v]} := by
  simp [apply,bad]

theorem typingPattern (id : String) (b : TypingBreadcrumb)
    (added : (apply s (.typeHole id) (.typing text cat i reader receipt d)).trail =
      s.trail ++ [.typing b]) :
    b.Valid ∧ b.observation.pattern = some ((cat.get i).1.patternId,(cat.get i).1.patternHash) := by
  by_cases h : ∃ t, EligibleIndex text s.mission (judgments s.trail) cat i t ∧ t.hole.id = id
  · obtain ⟨t,ok,rfl⟩ := h
    rw [applyTyping reader receipt d ok] at added
    simp only [LifecycleFirstFit.write,List.map_cons,List.map_nil,List.append_cancel_left_eq,
      List.cons.injEq,Entry.typing.injEq, and_true] at added
    subst b
    exact ⟨LifecycleFirstFit.validWrite ok reader receipt d,rfl⟩
  · rw [refusedTyping reader receipt d id h] at added
    simp at added
end Typing

def click (s : Saved) (v : Verdict) : Saved := apply s (choose s) v

theorem clickTyping {s : Saved} {text : String} {cat : Catalogue Unit} {i : Index cat} {r : Row}
    (ok : EligibleIndex text s.mission (judgments s.trail) cat i r) (chosen : choose s = .typeHole r.hole.id)
    (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let result := LifecycleFirstFit.write ok reader receipt d
    click s (.typing text cat i reader receipt d) =
      ⟨result.1, s.trail ++ result.2.map Entry.typing⟩ := by
  rw [click, chosen]
  exact applyTyping reader receipt d ok

theorem clickRefused {s : Saved} {text : String} {cat : Catalogue Unit} {i : Index cat}
    {id : String} (chosen : choose s = .typeHole id)
    (bad : ¬ ∃ t, EligibleIndex text s.mission (judgments s.trail) cat i t ∧ t.hole.id = id)
    (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let v := Verdict.typing text cat i reader receipt d
    click s v = {s with trail := s.trail ++ [.rejected (.typeHole id) v]} := by
  dsimp only
  rw [click, chosen]
  exact refusedTyping reader receipt d id bad

/-- A run of judged refusals, recording the index used by each click. -/
inductive Refusals (text : String) (cat : Catalogue Unit) : Saved → List (Index cat) → Prop where
  | nil (s) : Refusals text cat s []
  | cons {s i r is} (ok : EligibleIndex text s.mission (judgments s.trail) cat i r)
      (chosen : choose s = .typeHole r.hole.id) (reader : Finset Unit → HoleStatement) (receipt : String)
      (rest : Refusals text cat (click s (.typing text cat i reader receipt .inadequate)) is) :
      Refusals text cat s (i :: is)

theorem afterRefusal {s : Saved} {text : String} {cat : Catalogue Unit} {i : Index cat} {r : Row}
    (ok : EligibleIndex text s.mission (judgments s.trail) cat i r) (chosen : choose s = .typeHole r.hole.id)
    (reader : Finset Unit → HoleStatement) (receipt : String) (j : Index cat) (t : Row) :
    let a := click s (.typing text cat i reader receipt .inadequate)
    EligibleIndex text a.mission (judgments a.trail) cat j t ↔
      EligibleIndex text s.mission (judgments s.trail) cat j t ∧
        LifecycleFirstFit.question (cat.get j).1 ≠ LifecycleFirstFit.question (cat.get i).1 := by
  dsimp only
  rw [clickTyping ok chosen]
  rw [(LifecycleFirstFit.rejectedWrite ok reader receipt).1]
  simp only [List.map_cons,List.map_nil,judgments,List.filterMap_append,List.filterMap_cons,List.filterMap_nil]
  by_cases same : LifecycleFirstFit.question (cat.get j).1 = LifecycleFirstFit.question (cat.get i).1
  · exact iff_of_false (LifecycleFirstFit.refusedAgain ok reader receipt j same t) (fun h => h.2 same)
  · exact (LifecycleFirstFit.otherQuestion ok reader receipt j same t).trans (and_iff_left same).symm

theorem refusalBound {text : String} {cat : Catalogue Unit} {s : Saved} {is : List (Index cat)}
    (run : Refusals text cat s is) : is.length ≤ cat.length := by
  have inv : is.Nodup ∧ ∀ j ∈ is, ∃ t, EligibleIndex text s.mission (judgments s.trail) cat j t := by
    induction run with
    | nil => simp
    | @cons s i r is ok chosen reader receipt rest ih =>
      have old (j) (hj : j ∈ is) : ∃ t, EligibleIndex text s.mission (judgments s.trail) cat j t ∧
          LifecycleFirstFit.question (cat.get j).1 ≠ LifecycleFirstFit.question (cat.get i).1 := by
        obtain ⟨t,ht⟩ := ih.2 j hj
        exact ⟨t,(afterRefusal ok chosen reader receipt j t).mp ht⟩
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_,ih.1⟩,?_⟩
      · obtain ⟨_,_,ne⟩ := old i h
        exact ne rfl
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact ⟨r,ok⟩
        · obtain ⟨t,ht,_⟩ := old j hj
          exact ⟨t,ht⟩
  rw [← List.toFinset_card_of_nodup inv.1]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem rowBound {text : String} {cat : Catalogue Unit} {s : Saved} {is : List (Index cat)}
    (run : Refusals text cat s is) :
    is.length ≤ (s.mission.rows.filter fun t => decide (t.hole.typing = .untyped)).length * cat.length := by
  cases run with
  | nil => simp
  | @cons s i r is ok chosen reader receipt rest =>
    have pos : 0 < (s.mission.rows.filter fun t => decide (t.hole.typing = .untyped)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨ok.listed, decide_eq_true ok.untyped⟩)
    exact (refusalBound (.cons ok chosen reader receipt rest)).trans
      (Nat.le_mul_of_pos_left _ pos)

theorem clickPattern (s : Saved) (text : String) (cat : Catalogue Unit) (i : Index cat)
    (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict) (b : TypingBreadcrumb)
    (added : (click s (.typing text cat i reader receipt d)).trail = s.trail ++ [.typing b]) :
    b.Valid ∧ b.observation.pattern = some ((cat.get i).1.patternId,(cat.get i).1.patternHash) := by
  unfold click at added
  generalize choose s = a at added
  cases a with
  | typeHole id => exact typingPattern reader receipt d id b added
  | done => have h := congrArg List.length added; simp [apply] at h
  | _ => simp [apply] at added

theorem click_total (s : Saved) (v : Verdict) : ∃ t, click s v = t := ⟨_, rfl⟩

theorem done_stays (s : Saved) (h : delivered s = true) (v : Verdict) :
    choose s = .done ∧ click s v = s := by simp [click, choose, h, apply]

def retryG : ℝ := 9/50 * Real.log (27/40) + 41/50 * Real.log (123/10) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem retryScore : (direct (1/10)).expectedFreeEnergy obs attemptPolicy 0 = ↑retryG := by
  unfold direct base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (div_pos (LifecycleHoleAttemptModel.positive o) (by norm_num)).ne' h)]
  simp (disch := decide) [retryG, attemptPrediction, M, forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref,
    LifecycleHoleAttemptModel.provisionalPreference, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  norm_cast
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one]
  ring

theorem retryOrder : retryG < stopG := by
  unfold retryG stopG
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 27/40 by norm_num)
  have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10/9 by norm_num)
  have c := Real.log_le_sub_one_of_pos (show (0:ℝ) < 41/50 by norm_num)
  have d := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at b
  rw [show (41/50:ℝ) = (123/10)/15 by norm_num, Real.log_div (by norm_num) (by norm_num)] at c
  rw [show (5/4:ℝ) = 10 / 2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at d
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one,
    Real.log_div (show (9:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num)]
  norm_num at d
  have f := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16/15 by norm_num)
  rw [show (16/15:ℝ) = 2^4 / 15 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at f
  norm_num at f
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem half : direct (1/2) = base provisional := by
  unfold direct
  congr 1
  simp [provisional]
  norm_num

def Wins (s : Saved) (a : Action) (g : ℝ) : Prop :=
  choose s = a ∧ G s (idle s) = ↑stopG ∧ g < stopG ∧
  ∀ w : Work s, w.val = a → G s w = ↑g

theorem two (s : Saved) (a : Action) (h : delivered s = false)
    (ha : actions s = {a, .stop}) (hc : channel a = .attempt)
    (hp : prior s a = 1/2 ∨ prior s a = 1/10) :
    Wins s a (if prior s a = 1/2 then typeG else retryG) := by
  let w : Work s := ⟨a, by simp [ha]⟩
  have stop : G s (idle s) = ↑stopG := by
    rw [directG, show prior s (idle s).val = 1/2 from rfl, half]
    rw [← (LifecycleFirstStep.scores Example.single).2, LifecycleFirstStep.projection]
    rfl
  have work (u : Work s) (hu : u.val = a) : G s u = ↑(if prior s a = 1/2 then typeG else retryG) := by
    rw [directG, hu, hc]
    rcases hp with p | p
    · rw [p, if_pos rfl, half, ← (LifecycleFirstStep.scores Example.single).1, LifecycleFirstStep.projection]
      rfl
    · rw [p, if_neg (by norm_num)]
      exact retryScore
  have lt : (if prior s a = 1/2 then typeG else retryG) < stopG := by
    split
    · exact LifecycleFirstStep.order
    · exact retryOrder
  refine ⟨chooses s h w ?_, stop, lt, work⟩
  intro u ne
  have eq : u = idle s := by
    apply Subtype.ext
    have mem := Eq.mp (congrArg (fun t : Finset Action => u.val ∈ t) ha) u.property
    exact (Finset.mem_insert.mp mem).resolve_left (fun e => ne (Subtype.ext e)) |> Finset.mem_singleton.mp
  rw [eq, stop, work w rfl, EReal.coe_lt_coe_iff]
  exact lt

def state (x : StartInput) (k : HoleTyping) (b : ℚ) (l : List Entry) : Saved :=
  ⟨{ start x with
      rows := [{ row x with hole := { (row x).hole with typing := k }, belief := some b }]
      wantOf := if k = .untyped then (start x).wantOf else Function.update (start x).wantOf "initial" {()} }, l⟩

theorem typingChoice (x : StartInput) (l : List Entry) :
    Wins (state x .untyped (1/2) l) (.typeHole "initial") typeG := by
  have h := two (state x .untyped (1/2) l) (.typeHole "initial") (by simp [delivered, state, row])
    (by simp [actions, state, row, CanWork, canFill, Available]; exact Finset.pair_comm _ _) rfl (.inl rfl)
  simpa [prior, provisional] using h

theorem fillChoice (x : StartInput) (q : String) (b : ℚ) (l : List Entry) (h : b = 1/2 ∨ b = 1/10) :
    Wins (state x (.typed q) b l) (.attemptFill "initial") (if b = 1/2 then typeG else retryG) := by
  have p : prior (state x (.typed q) b l) (.attemptFill "initial") = b := by simp [prior, state, row]
  rw [← p]
  refine two _ _ ?_ ?_ rfl ?_
  · simp [delivered, state, row]
  · simp [actions, state, row, CanWork, canFill, Available]
    exact Finset.pair_comm _ _
  · rw [p]; exact h

def evidence (v : ObservationValue) : HoleObservation :=
  { LifecycleTurn.Examples.obs (9/10) (by norm_num) (by norm_num) with holeId := "initial", value := v }

/-- The synthetic mission says "Name required." The only fact is cited
as the obstacle, and the reader supplies the statement for its THEN. -/
def passage := "Name required."

def pattern (x : StartInput) : FittedPattern Unit where
  patternId := "name"
  patternHash := "name-v1"
  reading := x.text
  rowId := "initial"
  square := ⟨∅,{()},∅,{()},∅,1,zero_le_one,le_rfl⟩
  cite _ _ := ⟨0,14⟩
  fitter := "author"
  judge := "judge"
  tension _ _ _ := True
  ground _ _ _ _ := True
  result _ _ _ _ _ := True

def catalogue (x : StartInput) : Catalogue Unit := [(pattern x,.fits)]
def proposal (x : StartInput) (q : String) (v : TypingVerdict) :=
  Verdict.typing passage (catalogue x) ⟨0,by simp [catalogue]⟩ (fun _ => q) "adequacy-review" v

def judge (x : StartInput) (q : String) (v : TypingVerdict) :=
  LifecycleFirstFit.breadcrumb (row x) (pattern x) (fun _ => q) "adequacy-review" v

theorem eligible (x : StartInput) (l : List Entry)
    (fresh : LifecycleFirstFit.openQuestion (pattern x) (judgments l)) :
    EligibleIndex passage (start x) (judgments l) (catalogue x) ⟨0,by simp [catalogue]⟩ (row x) := by
  have cited : LifecycleFirstFit.Cited passage (row x) (pattern x) := by
    refine ⟨rfl,rfl,?_,by simp [pattern],by simp [pattern],by simp [pattern]⟩
    intro _ _
    change 0 < 14 ∧ 14 ≤ passage.utf8ByteSize
    decide +kernel
  have fit := (LifecycleFirstFit.start_has_fit x (pattern x) cited
    ⟨⟨(),by simp [pattern]⟩,trivial,trivial,trivial⟩).1
  exact ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,fit,
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,fit.2.2.2.2.1,fresh⟩

theorem typeClick (x : StartInput) (q : String) (l : List Entry) (v : TypingVerdict)
    (fresh : LifecycleFirstFit.openQuestion (pattern x) (judgments l)) :
    click (state x .untyped (1/2) l) (proposal x q v) =
      state x (if v = .adequate then .typed q else .untyped) (1/2) (l ++ [.typing (judge x q v)]) := by
  rw [click, (typingChoice x l).1]
  exact (applyTyping (s := state x .untyped (1/2) l) (fun _ => q) "adequacy-review" v
    (eligible x l fresh)).trans (by cases v <;> rfl)

theorem fillClick (x : StartInput) (q : String) (l : List Entry) (v : ObservationValue) :
    click (state x (.typed q) (1/2) l) (.fill q (evidence v)) =
      state x (if v = .passingWitness then .filled q else .typed q) (update (1/2) v)
        (l ++ [.fill q (evidence v) (1/2) (update (1/2) v)]) := by
  rw [click, (fillChoice _ _ _ _ (.inl rfl)).1]
  cases v <;> simp [apply, state, row, canFill, Available, writeFill, evidence, JudgeIndependent,
    provisional, LifecycleTurn.Examples.obs, show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def first (x : StartInput) (q : String) := click (resume x none) (proposal x q .adequate)
def second (x : StartInput) (q : String) := click (first x q) (.fill q (evidence .passingWitness))

theorem run_two (x : StartInput) (q : String) :
    Wins (resume x none) (.typeHole "initial") typeG ∧
    first x q = state x (.typed q) (1/2) [.typing (judge x q .adequate)] ∧
    typingBelief (first x q) "initial" = 9/10 ∧ delivered (first x q) = false ∧
    Wins (first x q) (.attemptFill "initial") typeG ∧
    second x q = state x (.filled q) (9/10) [.typing (judge x q .adequate),
      .fill q (evidence .passingWitness) (1/2) (9/10)] ∧ delivered (second x q) = true := by
  have one : first x q = state x (.typed q) (1/2) [.typing (judge x q .adequate)] :=
    typeClick x q [] .adequate (by simp [LifecycleFirstFit.openQuestion, judgments])
  have two : second x q = state x (.filled q) (9/10) [.typing (judge x q .adequate),
      .fill q (evidence .passingWitness) (1/2) (9/10)] := by
    rw [second, one, fillClick]
    norm_num [update, provisional, LifecycleTurn.Examples.instrument]
  rw [one, two]
  exact ⟨typingChoice x [], rfl, by norm_num [typingBelief, state, judge, LifecycleFirstFit.breadcrumb, LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal, pattern, row, provisional, LifecycleTurn.Examples.instrument], by simp [delivered, state, row],
    by simpa using fillChoice x q (1/2) [.typing (judge x q .adequate)] (.inl rfl), rfl, by simp [delivered, state, row]⟩

theorem oneRefusal (x : StartInput) (q : String) :
    Refusals passage (catalogue x) (resume x none) [⟨0,by simp [catalogue]⟩] :=
  .cons (eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments]))
    (typingChoice x []).1 (fun _ => q) "adequacy-review" (.nil _)

theorem exhausted (x : StartInput) (q : String) (extra : List Entry) (h : judgments extra = []) :
    let a := state x .untyped (1/2) (.typing (judge x q .inadequate) :: extra)
    let v := proposal x q .adequate
    choose a = .typeHole "initial" ∧
    click a v = {a with trail := a.trail ++ [.rejected (.typeHole "initial") v]} ∧
    LifecycleFirstFit.NoEligibleIndex passage a.mission (judgments a.trail) (catalogue x) ∧
    LifecycleFirstFit.CitedFit passage (LifecycleFirstFit.facts a.mission)
      (a.mission.wantOf (row x).hole.id) (row x) (pattern x) .fits := by
  let a := state x .untyped (1/2) (.typing (judge x q .inadequate) :: extra)
  have ok := eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments])
  have gap : LifecycleFirstFit.NoEligibleIndex passage a.mission (judgments a.trail) (catalogue x) := by
    intro i r e
    have zero : i = ⟨0,by simp [catalogue]⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    have eq : judgments a.trail = [judge x q .inadequate] := by
      change _ :: judgments extra = _
      rw [h]
    rw [eq] at e
    exact LifecycleFirstFit.refusedAgain ok (fun _ => q) "adequacy-review" _ rfl r e
  exact ⟨(typingChoice _ _).1,clickRefused (typingChoice _ _).1
    (by rintro ⟨r,e,_⟩; exact gap _ r e) _ _ _,gap,ok.fit⟩

def alternative (x : StartInput) := { pattern x with patternId := "name-alt" }
def retry (x : StartInput) (q : String) :=
  Verdict.typing passage ((alternative x,.fits) :: catalogue x) ⟨0,by simp⟩
    (fun _ => q) "adequacy-review" .adequate

theorem reopened (x : StartInput) (q : String) (extra : List Entry) (h : judgments extra = []) :
    let l : List Entry := .typing (judge x q .inadequate) :: extra
    let a := state x .untyped (1/2) l
    let cat : Catalogue Unit := (alternative x,.fits) :: catalogue x
    EligibleIndex passage a.mission (judgments a.trail) cat ⟨0,by simp [cat]⟩ (row x) ∧
    click a (retry x q) = state x (.typed q) (1/2) (l ++ [.typing (LifecycleFirstFit.breadcrumb
      (row x) (alternative x) (fun _ => q) "adequacy-review" .adequate)]) := by
  let l : List Entry := .typing (judge x q .inadequate) :: extra
  let a := state x .untyped (1/2) l
  have ok := eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments])
  have other : EligibleIndex passage a.mission (judgments a.trail) [(alternative x,.fits)] ⟨0,by simp⟩ (row x) :=
    ⟨ok.listed,ok.unique,ok.untyped,ok.fit,ok.work,ok.outstanding,by
      change LifecycleFirstFit.openQuestion (alternative x) (judge x q .inadequate :: judgments extra)
      rw [h]
      simp [LifecycleFirstFit.openQuestion,judge,LifecycleFirstFit.asked,
        LifecycleFirstFit.question,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,alternative,pattern]⟩
  have result := (LifecycleFirstFit.newPattern_then_fit (exhausted x q extra h).2.2.1 other).2.2
  exact ⟨result,(clickTyping (s := a) result (typingChoice x l).1 _ _ _).trans rfl⟩

theorem run_rejected (x : StartInput) (q : String) :
    let a := click (resume x none) (proposal x q .inadequate)
    let b := click a (retry x q)
    let c := click b (.fill q (evidence .passingWitness))
    choose a = .typeHole "initial" ∧ c.trail.length = 3 ∧ delivered c = true := by
  dsimp only
  rw [show resume x none = state x .untyped (1/2) [] from rfl]
  rw [typeClick x q [] .inadequate (by simp [LifecycleFirstFit.openQuestion,judgments])]
  simp only [show TypingVerdict.inadequate ≠ .adequate by decide, if_false,List.nil_append]
  rw [(reopened x q [] (by simp [judgments])).2,fillClick,(typingChoice _ _).1]
  simp [delivered, state, row]

theorem run_failed_fill (x : StartInput) (q : String) :
    let f := click (first x q) (.fill q (evidence .recordedMismatch))
    f = state x (.typed q) (1/10) [.typing (judge x q .adequate),
      .fill q (evidence .recordedMismatch) (1/2) (1/10)] ∧
    Wins f (.attemptFill "initial") retryG := by
  dsimp only
  rw [(run_two x q).2.1, fillClick]
  norm_num [update, provisional, LifecycleTurn.Examples.instrument,
    show ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  simpa using fillChoice x q (1/10) [.typing (judge x q .adequate),
    .fill q (evidence .recordedMismatch) (1/2) (1/10)] (.inr rfl)

theorem unnamed_run (q : String) :
    (startingHole Example.unnamed).2 = .nameBenefit ∧
    (second Example.unnamed q).mission.rows =
      [{ row Example.unnamed with hole := { (row Example.unnamed).hole with typing := .filled q }, belief := some (9/10) }] ∧ delivered (second Example.unnamed q) = true := by
  rw [(run_two Example.unnamed q).2.2.2.2.2.1]
  exact ⟨rfl, rfl, by simp [delivered, state, row]⟩

theorem wrong_hole (x : StartInput) (q : String) (o : HoleObservation) (h : o.holeId ≠ "initial") :
    let v := Verdict.fill q o
    click (first x q) v = { first x q with trail := (first x q).trail ++ [.rejected (.attemptFill "initial") v] } := by
  dsimp only
  rw [click, (run_two x q).2.2.2.2.1.1, (run_two x q).2.1]
  simp [apply, state, row, h]

/-- A filled row owing the sole fact blocks every index, even on a different row. -/
theorem sharedGoal (s : Saved) (t : Row) (listed : t ∈ s.mission.rows)
    (filled : LifecycleHoleContext.Filled t) (goal : () ∈ s.mission.wantOf t.hole.id)
    (text : String) (cat : Catalogue Unit) (i : Index cat) (r : Row) :
    ¬ EligibleIndex text s.mission (judgments s.trail) cat i r := by
  intro ok
  apply ok.outstanding
  intro v _
  cases v
  exact LifecycleHoleContext.held.mpr (.inr ⟨t,listed,filled,goal⟩)

def twoRows : Saved :=
  let x := Example.single
  let a := row x
  let done := { a with hole := { a.hole with typing := .filled "checked" } }
  let pending := { a with hole := { a.hole with id := "other" } }
  ⟨{ start x with rows := [done,pending], wantOf := fun _ => {()} },[]⟩

theorem blockedSecond (text : String) (cat : Catalogue Unit) (i : Index cat)
    (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let v := Verdict.typing text cat i reader receipt d
    actions twoRows = {.typeHole "other", .stop} ∧ choose twoRows = .typeHole "other" ∧
    (∀ r, ¬ EligibleIndex text twoRows.mission (judgments twoRows.trail) cat i r) ∧
    click twoRows v = {twoRows with trail := [.rejected (.typeHole "other") v]} ∧
    delivered (click twoRows v) = false := by
  have act : actions twoRows = {.typeHole "other", .stop} := by
    simp [actions,twoRows,row,CanWork,canFill,Available]
    exact Finset.pair_comm _ _
  have openRow : delivered twoRows = false := by simp [delivered,twoRows,row]
  have chosen := (two twoRows _ openRow act rfl (.inl rfl)).1
  have blocked (r : Row) := sharedGoal twoRows _ (List.mem_cons_self (l := _))
    ⟨rfl,"checked",rfl⟩ (by simp [twoRows]) text cat i r
  dsimp only
  rw [clickRefused chosen (by rintro ⟨r,h,_⟩; exact blocked r h)]
  exact ⟨act,chosen,blocked,rfl,openRow⟩

theorem resume_run (x : StartInput) (q : String) :
    click (resume x (some (first x q))) (.fill q (evidence .passingWitness)) = second x q := rfl

end
end DarkTower.WarMachine.LifecycleClick
