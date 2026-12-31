import DarkTower.WarMachine.SituatedAllowedPlans
import DarkTower.WarMachine.SituatedSmallState
import DarkTower.AIF.RunRecord

/-! # Records over the allowed plans

This completes TrialRecord.RunValid for a restriction to positive habit
support and uses SituatedAllowedPlans for the list. A directly produced
short record gets the same checks on each listed plan and the list check.
Neither this nor the full producer proves existence for every mission.
Named ties come from the trial's exact masses (massEq, tiedEq), not the record.
Learning from omitted plans or changing the support needs a fresh argument.
-/

namespace DarkTower.WarMachine.SituatedAllowedRecord
open DarkTower.AIF PolicyRollout
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {nP m nS nO nU H : ℕ} {ε : ℝ} (f : Fin m → Fin nP)

def shortStep (r : StepRecord nP nS nO nU H) : StepRecord m nS nO nU H :=
  { r with
    E := r.E ∘ f, policy := r.policy ∘ f, priorUnder := r.priorUnder ∘ f
    FBefore := r.FBefore ∘ f, logEvidence := r.logEvidence ∘ f, belief := r.belief ∘ f
    F := r.F ∘ f, risk := r.risk ∘ f, ambiguity := r.ambiguity ∘ f
    novelty := r.novelty ∘ f, G := r.G ∘ f, logPosterior := r.logPosterior ∘ f
    posterior := r.posterior ∘ f, logPrior := r.logPrior ∘ f, policyPrior := r.policyPrior ∘ f }

def shortened (R : TrialRecord nP nS nO nU H) (f : Fin m → Fin nP) : TrialRecord m nS nO nU H :=
  { R with step := fun t => (R.step t).map (shortStep f)
           eBefore := R.eBefore ∘ f, eAfter := R.eAfter ∘ f }

section Step
variable {r : StepRecord nP nS nO nU H} (h : r.PosteriorValid ε)
  (inj : Function.Injective f) (cover : ∀ p, 0 < (r.E p).value → p ∈ Set.range f)

theorem omittedZero (h : r.PosteriorValid ε) (p : Fin nP) (zero : ¬ 0 < (r.E p).value) :
    r.posterior p = 0 ∧ r.policyPrior p = 0 := by
  have no : ¬ r.Live p := fun l => zero l.2
  exact ⟨h.posterior_none p (by simpa using mt (h.logPosterior_iff p).mp no),
    h.prior_none p (by simpa using mt (h.logPrior_iff p).mp no)⟩

include h inj cover in
theorem sumKept (g : Fin nP → ℝ) (zero : ∀ p, r.posterior p = 0 → r.policyPrior p = 0 → g p = 0) :
    ∑ i, g (f i) = ∑ p, g p := by
  rw [← Finset.sum_image inj.injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  have z := omittedZero h p (fun pos => hp (Finset.mem_image.mpr
    ((cover p pos).elim fun i hi => ⟨i, Finset.mem_univ _, hi⟩)))
  exact zero p z.1 z.2

include h inj cover in
theorem estimate (s : Fin nS) :
    (∑ i, (shortStep f r).posterior i * (shortStep f r).beliefMass i s) =
      ∑ p, r.posterior p * r.beliefMass p s :=
  sumKept f h inj cover (fun p => r.posterior p * r.beliefMass p s) (by simp +contextual)

include h inj cover in
theorem actionMass (ht : r.step.val < H) (u : Fin nU) :
    (shortStep f r).actionMass ht u = r.actionMass ht u :=
  sumKept f h inj cover (fun p => if r.policy p ⟨r.step.val, ht⟩ = u then r.posterior p else 0)
    (by intro p z _; simp [z])

include h inj cover in
theorem predictedNext (ht : r.step.val < H) (s : Fin nS) :
    (shortStep f r).predictedNext ht s = r.predictedNext ht s :=
  sumKept f h inj cover (fun p => r.posterior p *
    ∑ v, r.B (r.policy p ⟨r.step.val, ht⟩) v s * r.beliefMass p v) (by simp +contextual)

include h inj cover in
theorem posterior : (shortStep f r).PosteriorValid ε where
  beta0_pos := h.beta0_pos
  beta_pos := h.beta_pos
  habit_nonneg i := h.habit_nonneg (f i)
  posterior_dist := ⟨fun i => h.posterior_dist.1 (f i), by
    rw [show (shortStep f r).posterior = r.posterior ∘ f from rfl, Function.comp_def,
      sumKept f h inj cover r.posterior (fun _ z _ => z)]
    exact h.posterior_dist.2⟩
  prior_dist := ⟨fun i => h.prior_dist.1 (f i), by
    rw [show (shortStep f r).policyPrior = r.policyPrior ∘ f from rfl, Function.comp_def,
      sumKept f h inj cover r.policyPrior (fun _ _ z => z)]
    exact h.prior_dist.2⟩
  logPosterior_iff i := h.logPosterior_iff (f i)
  logPrior_iff i := h.logPrior_iff (f i)
  posterior_none i := h.posterior_none (f i)
  prior_none i := h.prior_none (f i)
  posterior_exp i := h.posterior_exp (f i)
  prior_exp i := h.prior_exp (f i)
  posterior_odds i j := h.posterior_odds (f i) (f j)
  prior_odds i j := h.prior_odds (f i) (f j)
  precision := by
    change |r.beta0 - r.beta + ∑ i, (r.posterior (f i) - r.policyPrior (f i)) * r.G (f i)| ≤ ε
    rw [sumKept f h inj cover (fun p => (r.posterior p - r.policyPrior p) * r.G p)
      (by intro p z w; simp [z, w])]
    exact h.precision

theorem belief {rc : Rcv nS nO} (b : r.BeliefValidRcv rc ε) :
    (shortStep f r).BeliefValidRcv rc ε := by
  unfold StepRecord.BeliefValidRcv at b ⊢
  change (match r.likOf rc with
    | some lik => (shortStep f r).BeliefValidWith lik ε
    | none => (shortStep f r).BeliefValidNothing ε)
  generalize r.likOf rc = l at b ⊢
  cases l with
  | none => exact ⟨fun z i => b.first z (f i), fun i => b.prior_iff (f i),
      fun i => b.prior_dist (f i), fun i => b.belief_eq (f i),
      fun i => b.logEvidence_absent (f i), fun i => b.F_eq (f i)⟩
  | some lik => exact ⟨fun z i => b.first z (f i), fun i => b.prior_iff (f i),
      fun i => b.prior_dist (f i), fun i => b.belief_iff (f i), fun i => b.belief_dist (f i),
      fun i => b.bayes (f i), fun i => b.zero_iff (f i), fun i => b.F_iff (f i),
      fun i => b.logEvidence_iff (f i), fun i => b.logEvidence_eq (f i), fun i => b.F_eq (f i)⟩

theorem rollout (i : Fin m) (b : Fin nS → ℝ) (k : ℕ) :
    (shortStep f r).predState i b k = r.predState (f i) b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [StepRecord.predState, StepRecord.predState, ih]; rfl

theorem terms (g : r.GValid ε) : (shortStep f r).GValid ε := by
  refine ⟨?_, ?_, ?_, fun i => g.sum_eq (f i), fun i => g.novelty_zero (f i),
    fun i => g.ambiguity_zero (f i)⟩
  · intro i b hb
    simp only [StepRecord.riskOf, StepRecord.predOutcome, rollout]
    exact g.risk_eq (f i) b hb
  · intro i b hb
    simp only [StepRecord.ambiguityOf, rollout]
    exact g.ambiguity_eq (f i) b hb
  · intro i b hb
    simp only [StepRecord.noveltyOf, rollout]
    exact g.novelty_eq (f i) b hb

include inj cover in
theorem before {rc : Rcv nS nO} (v : r.ValidRcv rc ε) : (shortStep f r).ValidRcv rc ε where
  model := v.model
  preference := v.preference
  belief := belief f v.belief
  g := terms f v.g
  posterior := posterior f v.posterior inj cover
  action := ⟨fun s => by rw [estimate f v.posterior inj cover]; exact v.action.estimate s,
    v.action.action_iff, fun ht a ha u => by
      rw [actionMass f v.posterior inj cover, actionMass f v.posterior inj cover]
      exact v.action.most ht a ha u⟩
  handedDown := ⟨v.handedDown.handed_iff, fun ht d hd o => by
    simp only [predictedNext f v.posterior inj cover]
    exact v.handedDown.handed_eq ht d hd o, v.handedDown.first_iff, v.handedDown.first_eq⟩
  obs_said := v.obs_said

include inj cover in
theorem atStop {rc : Rcv nS nO} (v : r.ValidAtStop rc ε) : (shortStep f r).ValidAtStop rc ε :=
  ⟨v.model, v.preference, belief f v.belief, terms f v.g, posterior f v.posterior inj cover,
    fun s => by rw [estimate f v.posterior inj cover]; exact v.estimate s,
    v.no_action, v.nothing_handed, v.obs_said⟩

end Step

section Run
variable {R : TrialRecord nP nS nO nU H} (v : R.RunValid ε)
  (inj : Function.Injective f)
  (cover : ∀ t r, R.step t = some r → ∀ p, 0 < (r.E p).value → p ∈ Set.range f)

theorem readStep {t : Fin (H+1)} {u : StepRecord m nS nO nU H}
    (hu : (shortened R f).step t = some u) : ∃ r, R.step t = some r ∧ shortStep f r = u :=
  Option.map_eq_some_iff.mp hu

include v inj cover in
theorem runValid : (shortened R f).RunValid ε where
  step_iff t := by simp [shortened, v.step_iff]
  rcv_iff := v.rcv_iff
  smoothed_iff := v.smoothed_iff
  index t _ hu := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    exact v.index t r hr
  same t t' _ _ hu hu' := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    obtain ⟨r', hr', rfl⟩ := readStep f hu'
    obtain ⟨a, b, d, w, c, e, β, p⟩ := v.same t t' r r' hr hr'
    exact ⟨a, b, d, w, c, fun i => e (f i), β, congrArg (· ∘ f) p⟩
  before t _ rc ht hu hrc := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    exact before f inj (cover t r hr) (v.before t r rc ht hr hrc)
  atStop _ rc hu hrc := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    exact atStop f inj (cover _ r hr) (v.atStop r rc hr hrc)
  chain_none t ht _ _ hu hu' i hb := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    obtain ⟨r', hr', rfl⟩ := readStep f hu'
    exact v.chain_none t ht r r' hr hr' (f i) hb
  chain_some t ht _ _ hu hu' i b hb := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    obtain ⟨r', hr', rfl⟩ := readStep f hu'
    exact v.chain_some t ht r r' hr hr' (f i) b hb
  chain_F t ht _ _ hu hu' i := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    obtain ⟨r', hr', rfl⟩ := readStep f hu'
    exact v.chain_F t ht r r' hr hr' (f i)
  handed_D d hd := ⟨(v.handed_D d hd).1, fun t _ hu => by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    exact (v.handed_D d hd).2 t r hr⟩
  smoothed_dist := v.smoothed_dist
  smoothed_stop _ x hu hx := by
    obtain ⟨r, hr, rfl⟩ := readStep f hu
    exact v.smoothed_stop r x hr hx
  test_iff := v.test_iff
  test_met := v.test_met
  test_not_before := v.test_not_before

end Run

section Plans
open CascadeBuild SituatedAllowedPlans
variable {A : Type} [Fintype A] [DecidableEq A]
abbrev Plan (A : Type) (H : ℕ) := Policy (Move A Empty) H
abbrev Good (A : Type) := Finset A → Finset Empty → Prop

/-- A TrialRecord over the allowed plans. The index order names the plan in
every step. The omitted columns have no local belief, F, G, log, mass,
habit or chain checks. The action alphabet and horizon stay whole. -/
structure AllowedRecord (A : Type) (m nS nO nU H : ℕ) where
  run : TrialRecord m nS nO nU H
  plans : Fin m → Plan A H
  leftOut : ℕ

/-- Compare the list to the generated orders, with no table of all policies. -/
def checkList (generated : Finset (List (Move A Empty))) (plans : Fin m → Plan A H)
    (leftOut : ℕ) : Prop :=
  Function.Injective plans ∧ (Finset.univ.image plans).image List.ofFn = generated ∧
    leftOut = Fintype.card (Move A Empty) ^ H - m

instance (generated : Finset (List (Move A Empty))) (plans : Fin m → Plan A H) (leftOut : ℕ) :
    Decidable (checkList generated plans leftOut) := by
  unfold checkList Function.Injective
  infer_instance

def check (good : Good A) (plans : Fin m → Plan A H) (leftOut : ℕ) :=
  checkList ((orders good H).image (moves H)) plans leftOut

instance (good : Good A) (plans : Fin m → Plan A H) (leftOut : ℕ) :
    Decidable (check good plans leftOut) := inferInstanceAs (Decidable (checkList _ plans leftOut))

def boundTo (e : Habit (Plan A H)) (u : Fin nU ≃ Move A Empty)
    (R : TrialRecord m nS nO nU H) (plans : Fin m → Plan A H) :=
  ∀ t r, R.step t = some r → ∀ i, (u ∘ r.policy i) = plans i ∧ (r.E i).value = e.weight (plans i)

def Valid (d : AllowedRecord A m nS nO nU H) (good : Good A)
    (e : Habit (Plan A H)) (u : Fin nU ≃ Move A Empty) (ε : ℝ) :=
  d.run.RunValid ε ∧ check good d.plans d.leftOut ∧ boundTo e u d.run d.plans

variable {good : Good A} {e : Habit (Plan A H)} {plans : Fin m → Plan A H} {leftOut : ℕ}

theorem coverage (ok : ∀ π, 0 < e.weight π ↔ Allowable good π) :
    check good plans leftOut ↔ Function.Injective plans ∧
      (∀ π, π ∈ support e ↔ π ∈ Set.range plans) ∧ leftOut = Fintype.card (Plan A H) - m := by
  have eq : (orders good H).image (moves H) = (support e).image List.ofFn := by
    ext l
    constructor
    · intro hl
      obtain ⟨xs, hx, rfl⟩ := Finset.mem_image.mp hl
      have len : (moves H xs).length = H := by
        have lt := ((listed good xs).mp hx).2.1
        simp [moves]; omega
      obtain ⟨π, hπ⟩ : ∃ π : Plan A H, List.ofFn π = moves H xs := by
        generalize moves H xs = l at len ⊢
        generalize H = k at len ⊢
        subst k
        exact ⟨l.get, List.ofFn_get _⟩
      exact Finset.mem_image.mpr ⟨π, (exactList good e ok π).mpr
        (hπ ▸ Finset.mem_image.mpr ⟨xs, hx, rfl⟩), hπ⟩
    · exact fun hl => (Finset.mem_image.mp hl).elim fun π h =>
        h.2 ▸ (exactList good e ok π).mp h.1
  rw [check, checkList, eq, Fintype.card_fun, Fintype.card_fin]
  simp only [Finset.image_inj List.ofFn_injective, Finset.ext_iff, Finset.mem_image,
    Finset.mem_univ, true_and, Set.mem_range, iff_comm]

theorem missing (ok : ∀ π, 0 < e.weight π ↔ Allowable good π)
    (π : Plan A H) (positive : 0 < e.weight π) (absent : π ∉ Set.range plans) :
    ¬ check good plans leftOut := fun h =>
  absent ((((coverage ok).mp h).2.1 π).mp (by simp [support, positive]))

theorem repeated (i j : Fin m) (ne : i ≠ j) (same : plans i = plans j) :
    ¬ check good plans leftOut := fun h => ne (h.1 same)

theorem forbidden (ok : ∀ π, 0 < e.weight π ↔ Allowable good π)
    (i : Fin m) (bad : ¬ Allowable good (plans i)) : ¬ check good plans leftOut := by
  intro h
  have mem := (((coverage ok).mp h).2.1 (plans i)).mpr ⟨i, rfl⟩
  exact bad ((ok _).mp (Finset.mem_filter.mp mem).2)

def restrict (R : TrialRecord nP nS nO nU H) (all : Fin nP ≃ Plan A H)
    (plans : Fin m → Plan A H) (leftOut : ℕ) : AllowedRecord A m nS nO nU H :=
  ⟨shortened R (all.symm ∘ plans), plans, leftOut⟩

theorem fromFull {R : TrialRecord nP nS nO nU H} (all : Fin nP ≃ Plan A H)
    (u : Fin nU ≃ Move A Empty) (ok : ∀ π, 0 < e.weight π ↔ Allowable good π)
    (h : R.RunValid ε) (full : boundTo e u R all) (list : check good plans leftOut) :
    Valid (restrict R all plans leftOut) good e u ε := by
  let ix := all.symm ∘ plans
  have keep (t r) (hr : R.step t = some r) (p) (pos : 0 < (r.E p).value) : p ∈ Set.range ix := by
    rw [(full t r hr p).2] at pos
    obtain ⟨i, hi⟩ := ((coverage ok).mp list).2.1 (all p) |>.mp (by simp [support, pos])
    exact ⟨i, by simp [ix, hi]⟩
  refine ⟨runValid ix h (all.symm.injective.comp list.1) keep, list, ?_⟩
  intro t r hr i
  obtain ⟨z, hz, rfl⟩ := readStep ix hr
  have hcol := full t z hz (ix i)
  simpa [shortStep, ix, restrict] using hcol

end Plans

section Click
open CascadeBuild SituatedAllowedPlans SituatedSmallState
open LifecycleClick (Action ViewOn SavedOn delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
open SituatedNoReturn (seen)
variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (s : SavedOn V) {T : ℕ} (ht : 2 ≤ T) (c : ViewOn V) (fits : Catalogue V)
  (q : EndPrediction V A Empty) (t : Full V A T)

theorem missionCheck (p : Fin m → SituatedMissionTrial.Plan fits T) (n : ℕ) :
    check (SituatedMissionTrial.allowed c fits s) p n ↔ Function.Injective p ∧
      (∀ π, π ∈ support (SituatedMissionTrial.trial c fits s
        (SituatedHandOver.forecast c fits s) ht).gen.E ↔ π ∈ Set.range p) ∧
      n = Fintype.card (SituatedMissionTrial.Plan fits T) - m :=
  coverage (SituatedMissionTrial.supported c fits s _ ht)

theorem requestCheck (p : Fin m → Plan (Entry fits (requests c s)) T) (n : ℕ) :
    check (SituatedFitRow.allowed c fits s (requests c s)) p n ↔ Function.Injective p ∧
      (∀ π, π ∈ policies (SituatedFitRow.expanded c fits s (requests c s) ht) ↔ π ∈ Set.range p) ∧
      n = Fintype.card (Plan (Entry fits (requests c s)) T) - m :=
  coverage (SituatedFitRow.supported c fits s _ ht)

theorem bothMass (h : Agreement (finish s) q t) :
    mass (reduced (finish s) q t) (seen (finish s)) t.betaPrior 0 t.horizon_pos =
      t.actionMass (seen (finish s)) t.betaPrior 0 t.horizon_pos :=
  (massEq ..).trans h.mass.symm

def bothTies := Finset.univ.filter
  (selects (reduced (finish s) q t) (seen (finish s)) t.betaPrior 0 t.horizon_pos)

theorem bothTiesEq :
    bothTies s q t = SituatedSmallState.tied s (reduced (finish s) q t) := by
  rw [bothTies, selectEq]
  rfl

def bothWinners :=
  let rs := requests c s
  if SituatedNextMove.extra c s ≠ [] then
    (bothTies s (SituatedSplitRow.prediction c s fits rs (SituatedNextMove.extra c s).toFinset)
      (SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs (SituatedNextMove.extra c s).toFinset)
      (SituatedSplitRow.allowed c s fits rs (SituatedNextMove.extra c s).toFinset) ht)).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction fits rs (SituatedNextMove.extra c s).toFinset))
  else if rs = ∅ then
    (bothTies s (SituatedHandOver.forecast c fits s)
      (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)).image
        (SituatedNextMove.translate (SituatedNextMove.typing fits))
  else
    (bothTies s (SituatedFitRow.prediction c fits s rs)
      (SituatedFitRow.expanded c fits s rs ht)).image
        (SituatedNextMove.translate (Sum.elim (SituatedNextMove.typing fits) (fun i => .fitRow i.val)))

def bothChoose :=
  if delivered s then Action.done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s)
      ((bothWinners s ht c fits).biUnion fun u => match u with | none => ∅ | some a => {a})).getD
      (SituatedNextMove.handOver c s)

theorem bothChoice (hand : InHand c fits s) :
    bothChoose s ht c fits = SituatedNextMove.choose c fits s ht hand := by
  rw [← SituatedSmallState.sameChoice s ht c fits hand]
  simp only [bothChoose, bothWinners, bothTiesEq, SituatedSmallState.choose, SituatedSmallState.winners]
  rfl

end Click

namespace Example
open CascadeBuild SituatedAllowedPlans SituatedAllowedPlans.Example SituatedFitRow.Example

abbrev M := Move A Empty
def five : Fin 5 → Plan A 3 :=
  let h : M := .handOver
  let l : M := .addSquare a
  let r : M := .addSquare b
  ![![h, h, h], ![l, h, h], ![r, h, h], ![l, r, h], ![r, l, h]]

theorem distinct : Function.Injective five := by
  intro i j he
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have e₀ := congrFun he 0
    have e₁ := congrFun he 1
    simp [five, a, b] at e₀ e₁

abbrev g := SituatedFitRow.allowed view catalogue mixed MixedRequests
theorem present (i : Fin 5) : five i ∈ SituatedAllowedPlans.policies x := by
  rw [SituatedAllowedPlans.expandedList, Finset.mem_image]
  have entry (xs : List A) (nd : xs.Nodup) (lt : xs.length < 3)
      (eq : moves 3 xs = List.ofFn (five i)) :
      ∃ ys ∈ orders g 3, moves 3 ys = List.ofFn (five i) :=
    ⟨xs, (listed g xs).mpr ⟨nd, lt, both _ _⟩, eq⟩
  fin_cases i
  · exact entry [] (by simp) (by simp) rfl
  · exact entry [a] (by simp) (by simp) rfl
  · exact entry [b] (by simp) (by simp) rfl
  · exact entry [a, b] (by simp [a, b]) (by simp) rfl
  · exact entry [b, a] (by simp [a, b]) (by simp) rfl

theorem fiveChecked : check g five 22 := by
  apply (coverage (SituatedFitRow.supported view catalogue mixed MixedRequests (T := 3) (by decide))).mpr
  have eq : Finset.univ.image five = SituatedAllowedPlans.policies x := by
    apply Finset.eq_of_subset_of_card_le
    · intro π h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact present i
    · rw [Finset.card_image_of_injective _ distinct, Finset.card_univ, sizes.2]
      simp
  refine ⟨distinct, ?_, by rw [sizes.1]⟩
  intro π
  change π ∈ SituatedAllowedPlans.policies x ↔ _
  rw [← eq]
  simp

theorem fiveValid {R : TrialRecord 27 nS nO nU 3} (all : Fin 27 ≃ Plan A 3)
    (u : Fin nU ≃ M) (h : R.RunValid ε) (full : boundTo (habit x) u R all) :
    Valid (restrict R all five 22) g (habit x) u ε :=
  fromFull all u (SituatedFitRow.supported view catalogue mixed MixedRequests (by decide)) h full fiveChecked

theorem fourRefused : ¬ check g (fun i : Fin 4 => five i.castSucc) 23 := by
  apply missing (SituatedFitRow.supported view catalogue mixed MixedRequests (T := 3) (by decide))
    (five 4) (Finset.mem_filter.mp (present 4)).2
  rintro ⟨i, e⟩
  have eq : i.val = 4 := congrArg Fin.val (distinct e)
  exact (ne_of_lt i.isLt) eq

end Example
end
end DarkTower.WarMachine.SituatedAllowedRecord
