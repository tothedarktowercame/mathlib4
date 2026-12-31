import DarkTower.WarMachine.LifecycleFirstFit
import DarkTower.WarMachine.SituatedPlanSeparation
/-!
Extend situatedOpenBuildTrial and Readers.situatedOpenA with the second
judgment of LifecycleFirstFit. The product counts both readings in full.
The preference keeps canonicalPlan and is uniform on the entire new Option,
including none due. The finish is the point at the start, as in sameHeld:
typing establishes no fact and handing over an untyped row fills nothing.
The numerical settings are provisional. The two-step situated example uses
a reader that always reports fits, even for a false bit.
-/
namespace DarkTower.WarMachine.SituatedTypingChoice
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open LifecycleHole
open LifecycleFirstStep.Defaults (provisional)
noncomputable section
local instance : Fintype TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩
abbrev D := Option TypingVerdict
abbrev Bits (I : Type) := I → Bool
abbrev S (V I J : Type) := SituatedBuildState V I J (Bits I)
abbrev O (V I J : Type) := SituatedOpenOutcome V I J × D
def channel (b : Bool) (v : TypingVerdict) :=
  typingLikelihood provisional.instrument (if b then .adequate else .inadequate) v
theorem channelValues (b : Bool) :
    channel b .adequate = (if b then 9/10 else 1/10) ∧
    channel b .inadequate = (if b then 1/10 else 9/10) := by
  cases b <;> norm_num [channel, typingLikelihood, TypingTruth.asClaimTruth,
    TypingVerdict.asObservationValue, LifecycleTurn.instrumentLikelihood, provisional,
    LifecycleTurn.Examples.instrument]
theorem sumVerdicts (f : TypingVerdict → ℝ) : ∑ v, f v = f .adequate + f .inadequate := by
  rw [show (Finset.univ : Finset TypingVerdict) = {.adequate,.inadequate} by decide, Finset.sum_pair (by decide)]

variable {V I J E : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype E]
def adequacy (p : Partial I J) (h : Bits I) : D → ℝ :=
  match p.last with
  | none => noneDueMass
  | some i => dueMass (channel (h i))
omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem adequacySum (p : Partial I J) (h : Bits I) : ∑ a, adequacy p h a = 1 := by
  cases e : p.last with
  | none => rw [show adequacy p h = noneDueMass by simp [adequacy,e], sum_noneDueMass]
  | some i =>
    rw [show adequacy p h = dueMass (channel (h i)) by simp [adequacy,e],
      sum_dueMass, sumVerdicts, (channelValues _).1, (channelValues _).2]
    split <;> norm_num

def likelihood (rd : Readers I J E (Bits I)) (s : S V I J) (o : O V I J) :=
  rd.situatedOpenA s o.1 * adequacy s.build.1 s.build.2.2 o.2
theorem normalized (rd : Readers I J E (Bits I)) (s : S V I J) :
    ∑ o : O V I J, likelihood rd s o = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [likelihood, ← Finset.mul_sum, adequacySum, mul_one, rd.situatedOpenA_sum]

def preference (w : Finset V) : Preference (O V I J) where
  mass t o := (canonicalPlan w).mass t o.1 / 3
  nonneg t o := div_nonneg ((canonicalPlan w).nonneg t o.1) (by norm_num)
omit [DecidableEq I] [DecidableEq J] in
theorem preferenceSum (w : Finset V) : (preference (I := I) (J := J) w).IsCanonical := by
  intro t
  rw [Fintype.sum_prod_type]
  have hc : Fintype.card D = 3 := by decide
  simp only [preference, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum, ← Finset.sum_div, canonicalPlan_sum w t]
  norm_num
def stay : EndPrediction V I J where
  mass _ s f := if f = s then 1 else 0
  nonneg _ _ _ := by split <;> norm_num
  rowsum _ _ := by simp
local instance : DecidableEq (S V I J) := Classical.decEq _
def extend (rd : Readers I J E (Bits I)) (s : Finset V) (d : Hidden I (Bits I) → ℝ)
    (nn : ∀ h, 0 ≤ d h) (sum : ∑ h, d h = 1) :
    ForwardModel (S V I J) (O V I J) (Move I J) :=
  let m := rd.situatedOpenModel stay s d nn sum
  { B := m.B, B_nonneg := m.B_nonneg, B_rowsum := m.B_rowsum
    q₀ := m.q₀, q₀_nonneg := m.q₀_nonneg, q₀_sum := m.q₀_sum
    A := likelihood rd, A_colsum := normalized rd
    A_nonneg := fun z o => by
      apply mul_nonneg (rd.situatedOpenA_nonneg _ _)
      cases e : z.build.1.last <;> simp only [adequacy,e]
      · exact noneDueMass_nonneg _
      · apply dueMass_nonneg
        intro v
        cases v <;> simp only [(channelValues _).1,(channelValues _).2] <;> split <;> norm_num }

section Example
open LifecycleFirstFit.Example (catalogue text two i0 eligible0)
abbrev A := LifecycleFirstFit.Index catalogue
abbrev P := Partial A Empty
abbrev H := Hidden A (Bits A)
abbrev State := S (Fin 3) A Empty
abbrev Out := O (Fin 3) A Empty
abbrev M := Move A Empty
abbrev Plan := Policy M 2
def reader : Readers A Empty Unit (Bits A) where
  reader _ _ := SituatedPlanSeparation.readers.reader () true
  reader_nonneg _ _ := SituatedPlanSeparation.readers.reader_nonneg () true
  reader_sum _ _ := SituatedPlanSeparation.readers.reader_sum () true
  ran _ _ _ _ := 1
  ran_nonneg _ _ _ _ := zero_le_one
  ran_sum _ _ _ := by simp
  review _ _ _ := SituatedPlanSeparation.readers.review ∅ ∅ SituatedPlanSeparation.hidden
  review_nonneg _ _ _ := SituatedPlanSeparation.readers.review_nonneg ∅ ∅ _
  review_sum _ _ _ := SituatedPlanSeparation.readers.review_sum ∅ ∅ _
def settled (f : A → Bool) : ℝ := if f = fun _ => true then 1 else 0
def prior (_f : A → Bool) : ℝ := 1 / Fintype.card (Bits A)
def mass (f : Bits A → ℝ) (h : H) := f h.1 * (provisional.adequacy : ℝ) ^ Fintype.card A

variable (f : Bits A → ℝ) (nn : ∀ a, 0 ≤ f a) (total : ∑ a, f a = 1)
theorem massSum (total : ∑ a, f a = 1) : ∑ h, mass f h = 1 := by
  rw [Fintype.sum_prod_type]
  simp [mass,Bits,provisional,← Finset.mul_sum,← Finset.sum_mul,total]

def model := extend reader (∅ : Finset (Fin 3)) (mass f) (fun h => mul_nonneg (nn _) (by norm_num [provisional]))
  (massSum f total)
def wanted : Finset (Fin 3) := {0,1}
def trial (trail : List TypingBreadcrumb) : Trial State Out M 2 where
  gen := ⟨model f nn total, preference wanted,
    buildHabit (LifecycleFirstFit.good text two trail catalogue) (Habit.uniform _)⟩
  betaPrior := ⟨1,by norm_num⟩
  horizon_pos := by decide
def point (p : P) (h : H) : State := (∅,∅,p,h)
def path (σ : ℕ → M) : ℕ → P
  | 0 => start
  | n+1 => step (σ n) (path σ n)

theorem rollout (σ : ℕ → M) (n : ℕ) (s : State) :
    rolloutState (model f nn total) σ n s =
      if s.1 = ∅ ∧ s.2.1 = ∅ ∧ s.2.2.1 = path σ n then mass f s.2.2.2 else 0 := by
  induction n generalizing s with
  | zero =>
    change (if s.1 = ∅ ∧ s.2.2.1 = start then
      stay.mass start ∅ s.2.1 * mass f s.2.2.2 else 0) = _
    simp [stay,path]
    split_ifs <;> simp_all
  | succ n ih =>
    rcases s with ⟨a,b,c,x,y⟩
    rw [rolloutState_succ]
    simp_rw [ih]
    simp only [model,extend,Readers.situatedOpenModel,Fintype.sum_prod_type,ite_and]
    simp [situatedBuildKernel,SituatedBuildState.start,SituatedBuildState.finish,
      SituatedBuildState.build,stay,path,ite_and]
    split_ifs <;> simp_all
def visible (p : P) : SituatedOpenOutcome (Fin 3) A Empty :=
  ((∅,p),p.last.map (fun _ => .fits),if p.phase = .justHanded then some .fits else none)
theorem emit (p : P) (h : H) (o : Out) :
    likelihood reader (point p h) o =
      if o.1 = visible p then adequacy p h.2 o.2 else 0 := by
  rcases o with ⟨⟨a,v,w⟩,d⟩
  cases e : p.last <;> cases v <;> cases w <;>
    simp [likelihood,Readers.situatedOpenA,Readers.fitA,Readers.reviewA,reader,point,visible,
      SituatedBuildState.start,SituatedBuildState.build,e,dueMass,noneDueMass,SituatedPlanSeparation.readers] <;>
    split_ifs <;> simp_all [dueMass,noneDueMass]
include total in
theorem average (i : A) (g : Bool → ℝ) :
    (∑ h : H, mass f h * g (h.2 i)) = (g true + g false) / 2 := by
  let e : Bits A ≃ Bits A := ⟨fun h j => !(h j), fun h j => !(h j),
    by intro h; funext j; simp, by intro h; funext j; simp⟩
  let v (h : H) := mass f h * g (h.2 i)
  have he : (∑ h, v h) = ∑ h : H, v (h.1,e h.2) :=
    (Equiv.sum_comp ((Equiv.refl _).prodCongr e) v).symm
  have eq (h : H) : v h + v (h.1,e h.2) = mass f h * (g true + g false) := by
    change mass f h * g (h.2 i) + mass f h * g (!(h.2 i)) = _
    cases h.2 i <;> simp [mul_add,add_comm]
  change (∑ h, v h) = _
  apply eq_div_of_mul_eq (by norm_num)
  rw [mul_two]
  conv_lhs => rhs; rw [he]
  rw [← Finset.sum_add_distrib]
  simp_rw [eq]
  rw [← Finset.sum_mul, massSum f total, one_mul]
def pred (p : P) (d : D) : ℝ :=
  if p.last = none then noneDueMass d else if d = none then 0 else 1/2
theorem predict (σ : ℕ → M) (n : ℕ) (o : Out) :
    predictedOutcome (model f nn total) σ n o =
      if o.1 = visible (path σ n) then pred (path σ n) o.2 else 0 := by
  unfold predictedOutcome
  simp_rw [rollout f nn total]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_irrel]
  change (∑ a, ∑ b, likelihood reader (point (path σ n) (a,b)) o * mass f (a,b)) = _
  simp_rw [emit, ite_mul, zero_mul, Finset.sum_ite_irrel]
  split
  · rw [← Fintype.sum_prod_type (fun h : H => adequacy (path σ n) h.2 o.2 * mass f h)]
    generalize path σ n = p
    cases e : p.last with
    | none => simp [adequacy,e,pred,← Finset.mul_sum,massSum f total]
    | some i =>
      simp only [adequacy,e,pred,reduceCtorEq,if_false,mul_comm (dueMass _ _)]
      rw [average f total i (fun b => dueMass (channel b) o.2)]
      rcases o with ⟨_,_ | (_|_)⟩ <;> norm_num [dueMass,(channelValues _).1,(channelValues _).2] <;> simp
  · simp
def entropy : ℝ := -(9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))
theorem row (p : P) (h : H) :
    rowEntropy (model f nn total) (point p h) = if p.last = none then 0 else entropy := by
  rw [rowEntropy,Fintype.sum_prod_type]
  change -(∑ o, ∑ d, likelihood reader (point p h) (o,d) * Real.log (likelihood reader (point p h) (o,d))) = _
  simp_rw [emit]
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel]
  simp
  cases e : p.last with
  | none => simp [adequacy,e,noneDueMass]
  | some i =>
    simp [adequacy,e,dueMass,sumVerdicts,entropy,(channelValues _).1,(channelValues _).2]
    split <;> rw [Real.log_inv] <;> ring
theorem ambiguity (σ : ℕ → M) (n : ℕ) :
    stepAmbiguity (model f nn total) σ n = if (path σ n).last = none then 0 else entropy := by
  unfold stepAmbiguity
  simp_rw [rollout f nn total]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ite_and, ite_mul, zero_mul]
  simp [Finset.sum_ite_irrel]
  change (∑ a, ∑ b, mass f (a,b) * rowEntropy (model f nn total) (point (path σ n) (a,b))) = _
  simp_rw [row f nn total, ← Finset.sum_mul]
  rw [← Fintype.sum_prod_type (mass f), massSum f total, one_mul]
theorem price (n : ℕ) (p : P) (d : D) : (preference wanted).mass n (visible p,d) = 1/46080 := by
  have hp : Fintype.card P = 96 := by decide
  have hv : Fintype.card (Option Verdict) = 4 := by decide
  have hw : (Finset.univ : Finset (Finset (Fin 3))).filter (wanted ⊆ ·) = {wanted,Finset.univ} := by
    decide +kernel
  have h : ∑ o, (PlanPreference (I := A) (J := Empty) wanted).mass n o = 15360 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [PlanPreference,planPreferenceWith]
    have eq (x : Finset (Fin 3)) : (if wanted ⊆ x then (2:ℝ) else 1) =
        1 + (if wanted ⊆ x then 1 else 0) := by split <;> norm_num
    simp_rw [eq]
    simp only [Finset.sum_const,Finset.card_univ,hp,hv,Fintype.card_prod,nsmul_eq_mul,Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, hw]
    norm_num [show ({wanted,Finset.univ} : Finset (Finset (Fin 3))).card = 2 by decide +kernel]
  simp only [preference,canonicalPlan,normalizePlan,h]
  norm_num [PlanPreference,planPreferenceWith,visible,wanted]

theorem risk (σ : ℕ → M) (n : ℕ) :
    stepRisk (model f nn total) σ n ((preference wanted).mass n) =
      ↑(if (path σ n).last = none then Real.log 46080 else Real.log (46080/2)) := by
  rw [stepRisk, if_neg]
  · simp_rw [predict f nn total]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (visible (path σ n))]
    · simp [price,pred]
      split <;> norm_num [noneDueMass,show Fintype.card TypingVerdict = 2 by decide, ← EReal.coe_mul]
      ring
    · intro x _ hx
      simp [hx]
    · simp
  · rintro ⟨o,ho,hc⟩
    rw [predict f nn total] at ho
    obtain ⟨x,d⟩ := o
    split at ho
    · rename_i e
      change x = _ at e
      subst x
      rw [price] at hc
      norm_num at hc
    · exact (lt_irrefl _ ho).elim

/-- With a state-independent kind the two terms cancel its entropy.
The old observation is a point with preference c. This is the flat
control for the direct model, which has no KindCounts or novelty. -/
theorem flatStep (c : ℝ) (hc : 0 < c) (q : D → ℝ)
    (hs : ∑ a, q a = 1) :
    (∑ a, q a * Real.log (q a / (c/3))) - (∑ a, q a * Real.log (q a)) =
      Real.log (1/c) + Real.log 3 := by
  rw [← Finset.sum_sub_distrib]
  have eq (a : D) : q a * Real.log (q a / (c/3)) - q a * Real.log (q a) =
      q a * (Real.log (1/c) + Real.log 3) := by
    by_cases h : q a = 0
    · simp [h]
    rw [Real.log_div h (by positivity),Real.log_div hc.ne' (by norm_num),
      Real.log_div one_ne_zero hc.ne',Real.log_one]
    ring
  simp_rw [eq]
  rw [← Finset.sum_mul, hs, one_mul]
theorem flatComparison (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (q : D → ℝ)
    (hs : ∑ v, q v = 1) :
    let flat (c : ℝ) := (∑ v, q v * Real.log (q v / (c/3))) - (∑ v, q v * Real.log (q v))
    flat a < flat b ↔ Real.log (1/a) < Real.log (1/b) := by
  dsimp only
  rw [flatStep a ha q hs,flatStep b hb q hs,add_lt_add_iff_right]
def G (π : Plan) := expectedFreeEnergy (trial f nn total []).gen.model (trial f nn total []).horizon_pos π (trial f nn total []).gen.C
def hand : Plan := fun _ => .handOver
def add (i : A) : Plan := LifecycleFirstFit.sequence i
theorem scores (i : A) :
    G f nn total hand = ↑(2 * Real.log 46080) ∧
    G f nn total (add i) = ↑(Real.log (46080/2) + entropy + Real.log 46080) := by
  simp only [G,trial,expectedFreeEnergy,horizonEFE,Fin.sum_univ_two,stepTerm,risk,ambiguity,
    Fin.val_zero,Fin.val_one,hand,add,policySeq,path,LifecycleFirstFit.sequence,step,start]
  norm_num [← EReal.coe_add, ← EReal.coe_mul]
  simp [two_mul]

theorem strict (i : A) : G f nn total (add i) < G f nn total hand := by
  rw [(scores f nn total i).1,(scores f nn total i).2,EReal.coe_lt_coe_iff,
    Real.log_div (by norm_num) (by norm_num)]
  unfold entropy
  have bound (z : ℝ) (hz : 0 < z) : -z * Real.log z ≤ 1 - z := by
    have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)) hz.le
    rw [Real.log_div one_ne_zero hz.ne',Real.log_one,mul_sub z (1/z),mul_one_div,div_self hz.ne'] at e
    linarith
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  have e : Real.log (1/10) = -(3 * Real.log 2 + Real.log (5/4)) := by
    rw [one_div,Real.log_inv,show (10:ℝ) = 2^3 * (5/4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [e]
  linarith [bound (9/10) (by norm_num), Real.log_two_gt_d9]
theorem handAllowed : DarkTower.AIF.CascadeBuild.Allowable (LifecycleFirstFit.good text two [] catalogue) hand := by
  simp [DarkTower.AIF.CascadeBuild.Allowable,HandsOver,Tidy,Fresh,hand,stateOf,run,step,start,built,LifecycleFirstFit.good]

theorem exampleWins :
    DarkTower.AIF.CascadeBuild.Allowable (LifecycleFirstFit.good text two [] catalogue) hand ∧
    DarkTower.AIF.CascadeBuild.Allowable (LifecycleFirstFit.good text two [] catalogue) (add i0) ∧
    G settled (by intro a; unfold settled; split <;> norm_num) (by simp [settled]) (add i0) <
      G settled (by intro a; unfold settled; split <;> norm_num) (by simp [settled]) hand :=
  ⟨handAllowed,LifecycleFirstFit.allowable eligible0 le_rfl,strict _ _ _ _⟩
end Example
end
end DarkTower.WarMachine.SituatedTypingChoice
