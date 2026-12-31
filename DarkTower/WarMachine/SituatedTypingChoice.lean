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
theorem wantedTotal : ∑ x : Finset (Fin 3), factWeight wanted x = 32 := by
  rw [show (Finset.univ : Finset (Finset (Fin 3))) =
    {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} by decide +kernel]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [factWeight, factBase, wanted, Finset.inter_insert, Finset.singleton_inter,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem price (n : ℕ) (p : P) (d : D) : (preference wanted).mass n (visible p,d) = 1/147456 := by
  have hp : Fintype.card P = 96 := by decide
  have hv : Fintype.card (Option Verdict) = 4 := by decide
  have h : ∑ o, (PlanPreference (I := A) (J := Empty) wanted).mass n o = 49152 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [PlanPreference, Finset.sum_const,Finset.card_univ,hp,hv,Fintype.card_prod,
      nsmul_eq_mul,Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← Finset.mul_sum, wantedTotal]
    norm_num
  simp only [preference,canonicalPlan,normalizePlan,h]
  norm_num [PlanPreference,factWeight,factBase,visible,wanted]

theorem risk (σ : ℕ → M) (n : ℕ) :
    stepRisk (model f nn total) σ n ((preference wanted).mass n) =
      ↑(if (path σ n).last = none then Real.log 147456 else Real.log (147456/2)) := by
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
    G f nn total hand = ↑(2 * Real.log 147456) ∧
    G f nn total (add i) = ↑(Real.log (147456/2) + entropy + Real.log 147456) := by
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
/-!
The third step extends scores. The direct costed attempt uses the claim
belief and the provisional low-cost column. A square first changes no held
fact (sameHeld). The hand-over forecasts the finish that the next move sees.
EndPrediction takes a partial build and start only. It averages over the
fit and adequacy verdicts: it cannot condition the finish on the actual
judgment, so it loses the dependence of a pass on the earlier adequate
verdict. The decline and no-attempt branches leave the start alone.
-/
namespace Forecast
open LifecycleTurn LifecycleFirstFit
open scoped Classical
open LifecycleHoleAttemptCost (lowPoint)
def pass (b : ℚ) : ℝ :=
  LifecycleTurnEFE.attemptPrediction provisional.instrument lowPoint.mass lowPoint.mass b
    (some .passingWitness,.low)

theorem passing (b : ℚ) : pass b = 1/10 + 4/5 * (b : ℝ) := by
  have hu : (Finset.univ : Finset LifecycleTurnModel.SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} := by decide
  simp [pass,LifecycleTurnEFE.attemptPrediction,LifecycleTurnModel.likelihood,
    adapterLikelihood,instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument,
    lowPoint,hu]
  ring
def adequate (a : ℝ) := a * channel true .adequate + (1-a) * channel false .adequate
theorem adequateValue (a : ℝ) : adequate a = 1/10 + 4/5 * a := by
  simp [adequate,(channelValues _).1]
  ring
def chance (fit a : ℝ) (b : ℚ) := fit * adequate a * pass b
theorem fresh : chance 1 provisional.adequacy (1/2) = 1/4 := by
  norm_num [chance,adequateValue,passing,provisional]

variable {V I J : Type} [Fintype V] [DecidableEq V]
def mix (q : ℝ) (s u z : Finset V) : ℝ :=
  (if z = s then 1-q else 0) + (if z = s ∪ u then q else 0)

def forecast (y : I → Finset V) (q : I → ℝ) (prob : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    EndPrediction V I J where
  mass p s z := if h : p.phase = .justHanded ∧ ∃ i, p.squares = {i} then
    mix (q h.2.choose) s (y h.2.choose) z else if z = s then 1 else 0
  nonneg p s z := by
    split
    · rename_i h
      have := prob h.2.choose
      unfold mix
      split_ifs <;> linarith
    · split <;> norm_num
  rowsum p s := by
    simp [mix,Finset.sum_add_distrib]

variable (y : I → Finset V) (q : I → ℝ) (prob : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
theorem noSlot (p : Partial I J) (h : p.phase ≠ .justHanded ∨ p.squares = ∅)
    (s z : Finset V) : (forecast y q prob).mass p s z = if z = s then 1 else 0 := by
  rcases h with h|h <;> simp [forecast,h]
theorem slot (p : Partial I J) (i : I) (h : p.phase = .justHanded) (one : p.squares = {i})
    (s z : Finset V) : (forecast y q prob).mass p s z = mix (q i) s (y i) z := by
  have a : p.phase = .justHanded ∧ ∃ j, p.squares = {j} := ⟨h,i,one⟩
  have e := Finset.singleton_injective (one.symm.trans a.2.choose_spec)
  simp only [forecast,dif_pos a, e.symm]
abbrev grade := @factWeight V _
def riskAt (w s u : Finset V) (q : ℝ) : ℝ :=
  ∑ z, mix q s u z * Real.log (mix q s u z / grade w z)
theorem riskPair (w s u : Finset V) (q : ℝ) (h : s ∪ u ≠ s) :
    riskAt w s u q = (1-q) * Real.log ((1-q) / grade w s) +
      q * Real.log (q / grade w (s ∪ u)) := by
  unfold riskAt
  rw [← Finset.sum_subset (Finset.subset_univ {s,s ∪ u}),Finset.sum_pair h.symm]
  · simp [mix,h,h.symm]
  · intro z _ hz
    simp at hz
    simp [mix,hz.1,hz.2]
theorem riskPoint (w s u : Finset V) (q : ℝ) (h : s ∪ u = s) :
    riskAt w s u q = Real.log (1 / grade w s) := by
  rw [riskAt,Finset.sum_eq_single s]
  · simp [mix,h]
  · intro z _ hz; simp [mix,h,hz]
  · simp
theorem zeroFinish (w s u : Finset V) : riskAt w s u 0 = Real.log (1 / grade w s) := by
  simp [riskAt,mix]
def score (base : ℝ) (w s u : Finset V) (fit a : ℝ) (b : ℚ) :=
  base + riskAt w s u (chance fit a b)

omit [Fintype V] in
theorem coverage (w s u : Finset V) :
    (w ∩ (s ∪ u)).card = (w ∩ s).card + ((w \ s) ∩ u).card := by
  have eq : w ∩ (s ∪ u) = (w ∩ s) ∪ ((w \ s) ∩ u) := by
    ext x
    simp
    tauto
  rw [eq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp b).1).2 (Finset.mem_inter.mp a).2

theorem tie (base : ℝ) (w s u v : Finset V) (fit a : ℝ) (b : ℚ)
    (same : ((w \ s) ∩ u).card = ((w \ s) ∩ v).card) (change : s ∪ u = s ↔ s ∪ v = s) :
    score base w s u fit a b = score base w s v fit a b := by
  unfold score
  by_cases h : s ∪ u = s
  · rw [riskPoint _ _ _ _ h,riskPoint _ _ _ _ (change.mp h)]
  · rw [riskPair _ _ _ _ h,riskPair _ _ _ _ (mt change.mpr h)]
    simp [grade, factWeight, coverage, same]

theorem better (w s u v : Finset V) (q : ℝ) (hq : 0 < q) (_hl : q < 1)
    (hu : s ∪ u ≠ s) (hv : s ∪ v ≠ s)
    (more : ((w \ s) ∩ v).card < ((w \ s) ∩ u).card) :
    riskAt w s u q < riskAt w s v q := by
  rw [riskPair _ _ _ _ hu, riskPair _ _ _ _ hv]
  have lt : grade w (s ∪ v) < grade w (s ∪ u) := by
    apply weight_lt
    rw [coverage,coverage]
    exact Nat.add_lt_add_left more _
  have pos := weight_pos w (s ∪ v)
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hq (pos.trans lt)) (div_lt_div_of_pos_left hq pos lt)) hq) _

/-! Two alternatives on the initial row of the two-row example. The other
row is still outstanding. The wanted set is fixed before either typing. -/
open LifecycleFirstFit.Example (two text pattern alt input)
def whole := { pattern with
  square := { pattern.square with thenYields := wanted }
  result := fun _ _ _ _ u => u = wanted }
def cat : Catalogue (Fin 3) := [(whole,.fits),(alt,.fits)]
abbrev Id := Index cat
def a : Id := ⟨0,by decide⟩
def b : Id := ⟨1,by decide⟩
def yieldOf (i : Id) := (cat.get i).1.square.thenYields

theorem eligible : EligibleIndex text two [] cat a (LifecycleStart.row input) ∧ EligibleIndex text two [] cat b (LifecycleStart.row input) := by
  have e := LifecycleFirstFit.Example.eligible0
  refine ⟨⟨e.listed,e.unique,e.untyped,?_,e.work,?_,by simp [openQuestion],?_⟩,
    ⟨e.listed,e.unique,e.untyped,e.fit,e.work,e.outstanding,by simp [openQuestion],e.distinct⟩⟩
  · have fit := e.fit
    exact ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fit.2.2.2.2.1,
      fit.2.2.2.2.2.1,fit.2.2.2.2.2.2.1,fit.2.2.2.2.2.2.2.1,rfl⟩
  · intro h
    have e' := LifecycleFirstFit.factsHeld.mp (h (show (0 : Fin 3) ∈ yieldOf a by decide +kernel))
    simp [two,LifecycleFirstFit.Example.ctx0,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.other,LifecycleStart.row,LifecycleHoleContext.Filled] at e'
  · intro t ht _ ne
    rcases List.mem_cons.mp ht with h|h
    · exact (ne (congrArg (·.hole.id) h)).elim
    · rw [List.mem_singleton.mp h]; decide +kernel
abbrev P := Partial Id Empty
abbrev M := Move Id Empty
abbrev Plan := Policy M 3
def hand : Plan := fun _ => .handOver
def add (i : Id) : Plan := sequence i
def Q (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) : EndPrediction (Fin 3) Id Empty :=
  forecast yieldOf (fun _ => q) (fun _ => h)
def first (i : Id) : P := step (.addSquare i) start
def handed (i : Id) : P := step .handOver (first i)
theorem timing (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) (i : Id) (z : Finset (Fin 3)) :
    (Q q h).mass (first i) ∅ z = (if z = ∅ then 1 else 0) ∧
    (Q q h).mass (handed i) ∅ z = mix q ∅ (yieldOf i) z :=
  ⟨noSlot _ _ _ _ (.inl (by simp [first,step,start])) _ _,slot _ _ _ _ i rfl rfl _ _⟩
abbrev S3 := S (Fin 3) Id Empty
abbrev O3 := O (Fin 3) Id Empty
def rd : Readers Id Empty Unit (Bits Id) where
  reader _ _ := SituatedPlanSeparation.readers.reader () true
  reader_nonneg _ _ := SituatedPlanSeparation.readers.reader_nonneg () true
  reader_sum _ _ := SituatedPlanSeparation.readers.reader_sum () true
  ran _ _ _ _ := 1
  ran_nonneg _ _ _ _ := zero_le_one
  ran_sum _ _ _ := by simp
  review _ _ _ := SituatedPlanSeparation.readers.review ∅ ∅ SituatedPlanSeparation.hidden
  review_nonneg _ _ _ := SituatedPlanSeparation.readers.review_nonneg ∅ ∅ _
  review_sum _ _ _ := SituatedPlanSeparation.readers.review_sum ∅ ∅ _

def model3 (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) : ForwardModel S3 O3 M :=
  let m := extend rd (∅ : Finset (Fin 3)) (fun _ => 1/16) (by intro; norm_num) (by
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card (Hidden Id (Bits Id)) = 16 by decide +kernel]
    norm_num)
  { m with B := situatedBuildKernel (Q q h)
           B_nonneg := situatedBuildKernel_nonneg _
           B_rowsum := situatedBuildKernel_rowsum _ }

def trial3 (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) : Trial S3 O3 M 3 where
  gen := ⟨model3 q h,preference wanted,buildHabit (good text two [] cat) (Habit.uniform _)⟩
  betaPrior := ⟨1,by norm_num⟩
  horizon_pos := by decide
def scale : ℝ := 55296
theorem price3 (n : ℕ) (o : O3) : (preference wanted).mass n o = grade wanted o.1.1.1 / scale := by
  have hp : Fintype.card P = 36 := by decide
  have hv : Fintype.card (Option Verdict) = 4 := by decide
  have h : ∑ o, (PlanPreference (I := Id) (J := Empty) wanted).mass n o = 18432 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [PlanPreference, Finset.sum_const,Finset.card_univ,hp,hv,Fintype.card_prod,
      nsmul_eq_mul,Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← Finset.mul_sum, wantedTotal]
    norm_num
  simp only [preference,canonicalPlan,normalizePlan,h]
  norm_num [PlanPreference,grade,scale]
  ring
theorem finishRisk (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) :
    (∑ z, (Q q h).mass (handed i) ∅ z *
      Real.log ((Q q h).mass (handed i) ∅ z / (grade wanted z / scale))) =
    Real.log scale + riskAt wanted ∅ (yieldOf i) q := by
  simp_rw [(timing q h i _).2]
  have sum : ∑ z, mix q ∅ (yieldOf i) z = 1 := by simp [mix,Finset.sum_add_distrib]
  have eq (z : Finset (Fin 3)) : let x := mix q ∅ (yieldOf i) z
      x * Real.log (x / (grade wanted z / scale)) =
        x * Real.log scale + x * Real.log (x / grade wanted z) := by
    dsimp only
    by_cases hz : mix q ∅ (yieldOf i) z = 0
    · simp [hz]
    have hg : grade wanted z ≠ 0 := (weight_pos _ _).ne'
    have hs : scale ≠ 0 := by norm_num [scale]
    rw [Real.log_div hz (div_ne_zero hg hs), Real.log_div hg hs, Real.log_div hz hg]
    ring
  simp_rw [eq,Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul]
  rfl
abbrev F := Finset (Fin 3)
def seq3 (i : Id) := policySeq (by decide : 0 < 3) (add i)
def visible3 (i : Id) (z : F) : O3 := (((z,step .handOver (handed i)),none,none),none)

theorem atOne (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) (t : S3) :
    rolloutState (model3 q h) (seq3 i) 1 t =
      if t.1 = ∅ ∧ t.2.1 = ∅ ∧ t.2.2.1 = first i then 1/16 else 0 := by
  rcases t with ⟨x,y,p,u,v⟩
  simp [rolloutState,model3,extend,Readers.situatedOpenModel,situatedBuildKernel,
    SituatedBuildState.start,SituatedBuildState.finish,SituatedBuildState.build,
    seq3,policySeq,add,LifecycleFirstFit.sequence,stay,first, Q,forecast,step,start,ite_and,Fintype.sum_prod_type]
  split_ifs <;> rfl

theorem atTwo (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) (t : S3) :
    rolloutState (model3 q h) (seq3 i) 2 t =
      if t.1 = ∅ ∧ t.2.2.1 = handed i then (Q q h).mass (handed i) ∅ t.2.1 * (1/16) else 0 := by
  rcases t with ⟨x,y,p,u,v⟩
  rw [rolloutState_succ _ _ 1]
  simp_rw [atOne]
  simp [model3, situatedBuildKernel,SituatedBuildState.start,SituatedBuildState.finish,
    SituatedBuildState.build,seq3,policySeq,add,LifecycleFirstFit.sequence,handed,ite_and,Fintype.sum_prod_type]

theorem atThree (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) (s : S3) :
    rolloutState (model3 q h) (seq3 i) 3 s =
      if s.2.1 = s.1 ∧ s.2.2.1 = step .handOver (handed i) then
        (Q q h).mass (handed i) ∅ s.1 * (1/16) else 0 := by
  rw [rolloutState_succ _ _ 2]
  simp_rw [atTwo]
  rcases s with ⟨x,y,p,u,v⟩
  have last (s z : F) : (Q q h).mass (step .handOver (handed i)) s z = if z = s then 1 else 0 :=
    noSlot yieldOf (fun _ => q) (fun _ => h) (step .handOver (handed i))
    (.inl (by simp [handed,first,step,start])) s z
  simp [model3,situatedBuildKernel,SituatedBuildState.start,SituatedBuildState.finish,
    SituatedBuildState.build,seq3,policySeq,add,LifecycleFirstFit.sequence,handed,ite_and,Fintype.sum_prod_type]
  rw [show (Q q h).mass (step .handOver (step .handOver (first i))) x y = _ from last x y]
  split_ifs <;> simp
theorem readThree (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) (o : O3) (z : F) (u v : Bits Id) :
    (model3 q h).A (z,z,step .handOver (handed i),u,v) o = if o = visible3 i z then 1 else 0 := by
  rcases o with ⟨⟨⟨w,p⟩,v₁,v₂⟩,v₃⟩
  cases v₁ <;> cases v₂ <;> cases v₃ <;>
    simp [model3,extend,likelihood,Readers.situatedOpenA,Readers.fitA,Readers.reviewA,rd,visible3,
      SituatedBuildState.start,SituatedBuildState.build,handed,first,step,start,adequacy,noneDueMass,ite_and]
theorem outcomeThree (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) (o : O3) :
    predictedOutcome (model3 q h) (seq3 i) 3 o =
      if o = visible3 i o.1.1.1 then (Q q h).mass (handed i) ∅ o.1.1.1 else 0 := by
  unfold predictedOutcome
  simp_rw [atThree i q h]
  simp only [Fintype.sum_prod_type, ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_irrel,readThree]
  rw [Finset.sum_eq_single o.1.1.1]
  · norm_num [cat]
    split <;> ring
  · intro z _ hz
    have ne : o ≠ visible3 i z := fun e => hz (congrArg (fun x : O3 => x.1.1.1) e.symm)
    simp [ne]
  · simp

theorem riskThree (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) :
    stepRisk (model3 q h) (seq3 i) 3 ((preference wanted).mass 3) =
      ↑(Real.log scale + riskAt wanted ∅ (yieldOf i) q) := by
  rw [stepRisk,if_neg]
  · simp_rw [outcomeThree i q h,price3]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [visible3,Prod.mk.injEq,true_and,ite_and]
    rw [← finishRisk i q h]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (step .handOver (handed i))]
    · rw [Finset.sum_eq_single (none,none)]
      · rw [Finset.sum_eq_single none]
        · by_cases pos : 0 < (Q q h).mass (handed i) ∅ z
          · simp [pos]
          · simp [le_antisymm (not_lt.mp pos) ((Q q h).nonneg _ _ _)]
        · intro x _ ne; simp [ne]
        · simp
      · intro x _ ne; simp [ne]
      · simp
    · intro x _ ne; simp [ne]
    · simp
  · rintro ⟨o,_,ho⟩
    rw [price3] at ho
    exact (div_pos (weight_pos _ _) (by norm_num [scale])).ne' ho
theorem ambiguityThree (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) :
    stepAmbiguity (model3 q h) (seq3 i) 3 = 0 := by
  unfold stepAmbiguity
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [atThree]
  split
  · rename_i e
    rcases s with ⟨x,y,p,u,v⟩
    change y = x ∧ p = step .handOver (handed i) at e
    obtain ⟨rfl,rfl⟩ := e
    simp [rowEntropy,readThree,apply_ite Real.log]
  · simp
def offset := 3 * Real.log scale + entropy - Real.log 2
def G (i : Id) (q : ℝ) := offset + riskAt wanted ∅ (yieldOf i) q
def handG := 3 * Real.log scale
theorem scored (i : Id) (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1) :
    ↑(2 * Real.log scale + entropy - Real.log 2) +
      stepTerm (trial3 q h).gen.model (seq3 i) 3 (trial3 q h).gen.C.mass = ↑(G i q) := by
  simp only [trial3,stepTerm,ambiguityThree,riskThree,EReal.coe_zero,add_zero,← EReal.coe_add,G,offset]
  congr 1
  ring

theorem scores :
    G a (chance 1 provisional.adequacy (1/2)) =
      offset + (3/4 * Real.log (3/4) + 1/4 * Real.log (1/36)) ∧
    G b (chance 1 provisional.adequacy (1/2)) =
      offset + (3/4 * Real.log (3/4) + 1/4 * Real.log (1/4)) := by
  rw [fresh]
  unfold G
  rw [riskPair _ _ _ _ (by decide +kernel),riskPair _ _ _ _ (by decide +kernel)]
  norm_num [show ({0,1} : Finset (Fin 3)) ∩ {2} = ∅ by decide +kernel, yieldOf,cat,a,b,grade,factWeight,factBase,whole,alt,pattern,wanted,show ({0,1} : Finset (Fin 3)) ≠ {2} by decide +kernel]

theorem strict : G a (chance 1 provisional.adequacy (1/2)) < G b (chance 1 provisional.adequacy (1/2)) := by
  rw [scores.1,scores.2]
  linarith [Real.log_lt_log (by norm_num : (0:ℝ) < 1/36) (by norm_num : (1:ℝ)/36 < 1/4)]
theorem failComparison (f : Bits A → ℝ) (nn : ∀ t, 0 ≤ f t) (total : ∑ t, f t = 1)
    (i : Id) (j : A) :
    G i 0 - handG = (SituatedTypingChoice.G f nn total (SituatedTypingChoice.add j)).toReal -
      (SituatedTypingChoice.G f nn total SituatedTypingChoice.hand).toReal := by
  rw [(SituatedTypingChoice.scores f nn total j).1,(SituatedTypingChoice.scores f nn total j).2]
  simp only [EReal.toReal_coe]
  simp [G,zeroFinish,grade,factWeight,factBase,wanted,offset,handG,Real.log_div (by norm_num : (147456:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem partBetter (q : ℝ) (hq : 0 < q) (hl : q < 1) :
    G a q < offset + riskAt wanted ∅ {0} q ∧ offset + riskAt wanted ∅ {0} q < G b q := by
  constructor <;> apply add_lt_add_right <;> apply better _ _ _ _ q hq hl <;>
    decide +kernel

/-- With finite weights the standard score can favour uncertainty over
certainty. This is a property of the score, not a correction to the forecast. -/
theorem uncertain : G a (9/10) < G a 1 := by
  unfold G
  rw [riskPair _ _ _ _ (by decide +kernel), riskPair _ _ _ _ (by decide +kernel)]
  norm_num [grade,factWeight,factBase,wanted,yieldOf,cat,a,whole,pattern]
  linarith [Real.log_lt_log (by norm_num : (0:ℝ) < 1/10) (by norm_num : (1:ℝ)/10 < 1/9)]

/-! The first two terms of scored and the three terms of handG, evaluated
on the same trial3 rollouts as riskThree. Finish is hidden at these steps. -/
variable (q : ℝ) (h : 0 ≤ q ∧ q ≤ 1)

def handPath : ℕ → P
  | 0 => start
  | n+1 => step .handOver (handPath n)

theorem atHand (n : ℕ) (s : S3) :
    rolloutState (model3 q h) (policySeq (by decide : 0 < 3) hand) n s =
      if s.1 = ∅ ∧ s.2.1 = ∅ ∧ s.2.2.1 = handPath n then 1/16 else 0 := by
  rcases s with ⟨x,y,p,u,v⟩
  induction n generalizing x y p u v with
  | zero =>
    simp [rolloutState,model3,extend,Readers.situatedOpenModel,stay,handPath,ite_and,
      SituatedBuildState.start,SituatedBuildState.finish,SituatedBuildState.build]
    split_ifs <;> simp_all
  | succ n ih =>
    have empty (k : ℕ) : (handPath k).squares = ∅ := by
      induction k with
      | zero => rfl
      | succ k hk => rw [handPath]; unfold step; split <;> exact hk
    have point (z : F) : (Q q h).mass (step .handOver (handPath n)) ∅ z = if z = ∅ then 1 else 0 :=
      noSlot _ _ _ _ (.inr (empty (n+1))) _ _
    rw [rolloutState_succ]
    simp_rw [ih]
    simp [model3,situatedBuildKernel,SituatedBuildState.start,SituatedBuildState.build,
      SituatedBuildState.finish,policySeq,hand,ite_and,Fintype.sum_prod_type,handPath,point]
    split_ifs <;> simp_all

def seen (p : P) : SituatedOpenOutcome (Fin 3) Id Empty :=
  ((∅,p),p.last.map (fun _ => .fits),if p.phase = .justHanded then some .fits else none)

theorem readEarly (p : P) (y : F) (u v : Bits Id) (o : O3) :
    (model3 q h).A (∅,y,p,u,v) o = if o.1 = seen p then adequacy p v o.2 else 0 := by
  rcases o with ⟨⟨a,b,c⟩,d⟩
  cases e : p.last <;> cases b <;> cases c <;>
    simp [model3,extend,likelihood,Readers.situatedOpenA,Readers.fitA,Readers.reviewA,rd,seen,
      SituatedBuildState.start,SituatedBuildState.build,e,dueMass,noneDueMass,SituatedPlanSeparation.readers] <;>
    split_ifs <;> simp_all [dueMass,noneDueMass]

theorem rowEarly (p : P) (y : F) (u v : Bits Id) :
    rowEntropy (model3 q h) (∅,y,p,u,v) = if p.last = none then 0 else entropy := by
  rw [rowEntropy,Fintype.sum_prod_type]
  simp_rw [readEarly]
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel]
  simp
  cases e : p.last with
  | none => simp [adequacy,e,noneDueMass]
  | some i =>
    simp [adequacy,e,dueMass,sumVerdicts,entropy,(channelValues _).1,(channelValues _).2]
    split <;> rw [Real.log_inv] <;> ring

def predicted (p : P) (d : D) : ℝ :=
  if p.last = none then noneDueMass d else if d = none then 0 else 1/2

theorem averageEarly (p : P) (d : D) :
    (∑ v : Bits Id, adequacy p v d) = 4 * predicted p d := by
  cases e : p.last with
  | none => norm_num [adequacy,e,predicted,Bits,cat]
  | some i =>
    let flip : Bits Id ≃ Bits Id := ⟨fun v j => !(v j), fun v j => !(v j),
      by intro v; funext j; simp, by intro v; funext j; simp⟩
    rw [← mul_left_cancel_iff_of_pos (by norm_num : (0:ℝ) < 2),two_mul]
    conv_lhs => rhs; rw [← Equiv.sum_comp flip (fun v => adequacy p v d)]
    rw [← Finset.sum_add_distrib]
    have eq (v : Bits Id) : adequacy p v d + adequacy p (flip v) d = 2 * predicted p d := by
      change adequacy p v d + adequacy p (fun j => !(v j)) d = _
      cases d <;> simp [adequacy,e,predicted,dueMass]
      rename_i w
      cases w <;> cases v i <;> norm_num [(channelValues _).1,(channelValues _).2]
    simp_rw [eq]
    norm_num [Bits,cat]
    ring

theorem earlyTerm (σ : ℕ → M) (n : ℕ) (p : P) (d : F → ℝ) (sum : ∑ y, d y = 1)
    (roll : ∀ s, rolloutState (model3 q h) σ n s =
      if s.1 = ∅ ∧ s.2.2.1 = p then d s.2.1 * (1/16) else 0) :
    stepTerm (model3 q h) σ n (preference wanted).mass =
      ↑(if p.last = none then Real.log scale else Real.log (scale/2) + entropy) := by
  have pred (o : O3) : predictedOutcome (model3 q h) σ n o =
      if o.1 = seen p then predicted p o.2 else 0 := by
    unfold predictedOutcome
    simp_rw [roll]
    simp only [Fintype.sum_prod_type,ite_and,mul_ite,mul_zero]
    simp [Finset.sum_ite_irrel,readEarly,← Finset.sum_mul,averageEarly,Bits,cat]
    split
    · rw [← Finset.mul_sum,← Finset.sum_mul,sum]
      ring
    · simp
  have amb : stepAmbiguity (model3 q h) σ n = if p.last = none then 0 else entropy := by
    unfold stepAmbiguity
    simp_rw [roll]
    simp only [Fintype.sum_prod_type,ite_and,ite_mul,zero_mul]
    simp [Finset.sum_ite_irrel,rowEarly,Bits,cat]
    split
    · simp
    · ring_nf
      rw [← Finset.sum_mul,sum,one_mul]
  rw [stepTerm,amb,stepRisk,if_neg]
  · simp_rw [pred]
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (seen p)]
    · have price (v : D) : (preference wanted).mass n (seen p,v) = 1/scale := by
        rw [price3]
        norm_num [seen,grade,factWeight,factBase,wanted]
      simp [price,predicted]
      split <;> norm_num [noneDueMass,show Fintype.card TypingVerdict = 2 by decide, ← EReal.coe_mul,
        ← EReal.coe_add,scale]
      ring
    · intro x _ ne; simp [ne]
    · simp
  · rintro ⟨o,_,ho⟩
    rw [price3] at ho
    exact (div_pos (weight_pos _ _) (by norm_num [scale])).ne' ho

theorem firstTwo (i : Id) :
    stepTerm (trial3 q h).gen.model (seq3 i) 1 (trial3 q h).gen.C.mass +
      stepTerm (trial3 q h).gen.model (seq3 i) 2 (trial3 q h).gen.C.mass =
      ↑(2 * Real.log scale + entropy - Real.log 2) := by
  let d : F → ℝ := fun y => if y = ∅ then 1 else 0
  have one := earlyTerm q h (seq3 i) 1 (first i) d (by simp [d]) (by
    intro s
    rw [atOne]
    simp [d,ite_and]
    split_ifs <;> simp_all)
  have two := earlyTerm q h (seq3 i) 2 (handed i) ((Q q h).mass (handed i) ∅)
    ((Q q h).rowsum _ _) (atTwo i q h)
  change stepTerm (model3 q h) (seq3 i) 1 (preference wanted).mass +
    stepTerm (model3 q h) (seq3 i) 2 (preference wanted).mass = _
  rw [one,two]
  simp only [show (first i).last = some i from rfl,show (handed i).last = none from rfl,
    reduceCtorEq,if_false,if_true,← EReal.coe_add]
  rw [Real.log_div (by norm_num [scale]) (by norm_num)]
  apply congrArg (fun r : ℝ => (r : EReal))
  ring

theorem handTerm (n : ℕ) :
    stepTerm (trial3 q h).gen.model (policySeq (by decide : 0 < 3) hand) n (trial3 q h).gen.C.mass =
      ↑(Real.log scale) := by
  have e := earlyTerm q h (policySeq (by decide : 0 < 3) hand) n (handPath n)
    (fun y => if y = ∅ then 1 else 0) (by simp) (by
      intro s
      rw [atHand]
      simp [ite_and]
      split_ifs <;> simp_all)
  have last : (handPath n).last = none := by
    cases n with
    | zero => rfl
    | succ k => rw [handPath]; unfold step; split <;> rfl
  rw [if_pos last] at e
  exact e

def initial : O3 := (seen start,none)

theorem initialBelief (o : ℕ → O3) (obs : o 0 = initial) (π : Plan) :
    (trial3 q h).beliefUnder o π 0 = some (initialBeliefAsBelief (model3 q h)) := by
  let m := model3 q h
  have law (s : S3) : m.A s initial * m.q₀ s = m.q₀ s := by
    rcases s with ⟨x,y,p,u,v⟩
    change m.A (x,y,p,u,v) initial * (if x = ∅ ∧ p = start then
      stay.mass start ∅ y * (1/16) else 0) =
      if x = ∅ ∧ p = start then stay.mass start ∅ y * (1/16) else 0
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      simp [m,readEarly,initial,adequacy,start,noneDueMass]
    · simp
  have prob : ExactBeliefTrajectory.observationProbability m.A noTransition initial (initialBeliefAsBelief m).p = 1 := by
    rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
    change (∑ s, m.A s initial * m.q₀ s) = 1
    simp_rw [law]
    exact m.q₀_sum
  rw [Trial.beliefUnder,obs]
  change bayesUpdate m noTransition _ initial (initialBeliefAsBelief m) = _
  have eq := bayesUpdate_p m noTransition noTransition_nonneg initial (initialBeliefAsBelief m)
  rw [exactBeliefUpdate_def,ExactBeliefTrajectory.exactUpdate,predictedState_noTransition,prob,
    if_neg one_ne_zero] at eq
  generalize bayesUpdate m noTransition noTransition_nonneg initial (initialBeliefAsBelief m) = b at eq ⊢
  simp only [initialBeliefAsBelief,law,div_one] at eq
  cases b with
  | none => cases eq
  | some x =>
    have same (u v : Belief S3) (e : u.p = v.p) : u = v := by
      cases u
      cases v
      cases e
      rfl
    exact congrArg some (same _ _ (Option.some.inj eq))

theorem trialSum (o : ℕ → O3) (obs : o 0 = initial) (π : Plan) :
    (trial3 q h).expectedFreeEnergy o π 0 =
      stepTerm (trial3 q h).gen.model (policySeq (by decide : 0 < 3) π) 1 (trial3 q h).gen.C.mass +
      stepTerm (trial3 q h).gen.model (policySeq (by decide : 0 < 3) π) 2 (trial3 q h).gen.C.mass +
      stepTerm (trial3 q h).gen.model (policySeq (by decide : 0 < 3) π) 3 (trial3 q h).gen.C.mass := by
  rw [Trial.expectedFreeEnergy,initialBelief q h o obs]
  simp only [trial3, show 0 < 3 by decide, dif_pos,planningModel_initial,Trial.noveltyFrom,
    Trial.noveltyStep,mul_zero,Finset.sum_const_zero,EReal.coe_zero,sub_zero]
  rw [expectedFreeEnergy_def,horizonEFE,Fin.sum_univ_three]
  have rest : restOfPolicy π 0 = π := by funext i; simp [restOfPolicy]
  rw [rest]
  rfl

theorem typingG (o : ℕ → O3) (obs : o 0 = initial) (i : Id) :
    (trial3 q h).expectedFreeEnergy o (add i) 0 = ↑(G i q) := by
  rw [trialSum q h o obs,← scored i q h,← firstTwo q h i]
  rfl

theorem handScore (o : ℕ → O3) (obs : o 0 = initial) :
    (trial3 q h).expectedFreeEnergy o hand 0 = ↑handG := by
  rw [trialSum q h o obs,handTerm q h 1,handTerm q h 2,handTerm q h 3]
  simp only [handG,← EReal.coe_add]
  apply congrArg (fun r : ℝ => (r : EReal))
  ring

theorem trialStrict (o : ℕ → O3) (obs : o 0 = initial)
    (bounds : 0 ≤ chance 1 provisional.adequacy (1/2) ∧ chance 1 provisional.adequacy (1/2) ≤ 1) :
    (trial3 _ bounds).expectedFreeEnergy o (add a) 0 <
      (trial3 _ bounds).expectedFreeEnergy o (add b) 0 := by
  rw [typingG _ _ o obs,typingG _ _ o obs,EReal.coe_lt_coe_iff]
  exact strict

end Forecast
end
end DarkTower.WarMachine.SituatedTypingChoice
