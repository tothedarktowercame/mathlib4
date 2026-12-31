import DarkTower.WarMachine.SelectionLumped
import DarkTower.WarMachine.WholeClick

/-!
Can this mission do useful work unattended? Keep this belief beside the
benefit belief. Multiplying the two forecasts assumes independence. A useful
part counts as fully as the whole. A fill does not distinguish them.

A failed fill is evidence about one attempt on one row. Provisionally we
read it as evidence about the mission. We read every saved fill in order,
without resetting on a text change or retyping. A refused fit, refused typing
or none-fits answer says nothing here. The instrument has only two values.
A run without a fill gives no reading. Evidence held only in a split record
is invisible here. A fill saved twice counts twice, so the reading must
ultimately rest on distinct attempts (entry 6). No saved return is read.

The provisional weight for getting nowhere is 0.3. A small doubt can still
score better than certainty. A pick that cannot begin forecasts not yet
evaluated if useful work is possible and stop the line otherwise. Live
selection and its record still use the old score.
-/
namespace DarkTower.WarMachine.SelectionFeasibility
open DarkTower.AIF.Carriers DarkTower.AIF.SlowUpdate
open CTauClassPreference CascadeEFE SelectionLumped
open LifecycleTurn (ObservationValue instrumentLikelihood)
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

inductive State where | nothing | part | all
  deriving DecidableEq, Fintype, Nonempty

theorem states : (Finset.univ : Finset State) = {.nothing,.part,.all} := by decide
theorem observations : (Finset.univ : Finset ObservationValue) =
    {.passingWitness,.recordedMismatch} := by decide

def prior : Belief State :=
  ⟨fun _ => 1/3, fun _ => by norm_num, by
    rw [Finset.sum_const,Finset.card_univ]
    norm_num [show Fintype.card State = 3 by decide]⟩

def chance (b : Belief State) := b.p .part + b.p .all

theorem bounds (b : Belief State) : 0 ≤ chance b ∧ chance b ≤ 1 := by
  have h := b.sum_one
  simp [states] at h
  exact ⟨add_nonneg (b.nonneg _) (b.nonneg _), by unfold chance; linarith [b.nonneg .nothing]⟩

def likelihood (s : State) := instrumentLikelihood provisional.instrument
  (if s = .nothing then .fails else .holds)

theorem positive (s : State) (o : ObservationValue) : 0 < likelihood s o := by
  cases s <;> cases o <;>
    simp (disch := decide) [likelihood,instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument] <;>
    norm_num

def channel : ProbabilityKernel State ObservationValue :=
  finiteKernel likelihood (fun s o => (positive s o).le) (by
    intro s
    cases s <;> simp (disch := decide) [observations,Finset.sum_insert,likelihood,
      instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument])

theorem evidence (os : List ObservationValue) : 0 < evid prior.p channel os := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro s _
  have h : 0 < lik channel os s := by
    induction os with
    | nil => simp [lik]
    | cons o os ih =>
      change 0 < likelihood s o * lik channel os s
      exact mul_pos (positive _ _) ih
  exact mul_pos (by norm_num [prior]) h

def belief (os : List ObservationValue) := update prior channel os (evidence os)

theorem order {xs ys : List ObservationValue} (h : xs.Perm ys) : belief xs = belief ys := by
  have same : lik channel xs = lik channel ys := funext fun s => (h.map (channel.mass s)).prod_eq
  have ev : evid prior.p channel xs = evid prior.p channel ys := by simp only [evid,same]
  have eq : (belief xs).p = (belief ys).p := by
    funext s
    simp only [belief,update,post,same,ev]
  cases hx : belief xs
  cases hy : belief ys
  rw [hx,hy] at eq
  simp_all

theorem initial : chance (belief []) = 2/3 := by
  norm_num [chance,belief,update,post,evid,prior,lik,show Fintype.card State = 3 by decide]

theorem mismatch : chance (belief [.recordedMismatch]) = 2/11 := by
  simp (disch := decide) [chance,belief,update,post,evid,prior,states,Finset.sum_insert,lik,channel,finiteKernel,
    likelihood,instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument]
  norm_num

theorem twice : chance (belief [.recordedMismatch,.recordedMismatch]) = 2/83 := by
  simp (disch := decide) [chance,belief,update,post,evid,prior,states,Finset.sum_insert,lik,channel,finiteKernel,
    likelihood,instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument]
  norm_num

def readings {V : Type} [Fintype V] [DecidableEq V] (s : LifecycleClick.SavedOn V) :=
  s.trail.filterMap fun
    | .fill _ o _ _ _ => some o.value
    | _ => none

def read {V : Type} [Fintype V] [DecidableEq V] (s : LifecycleClick.SavedOn V) :=
  belief (readings s)

/-- Provisional weight for a click that got nowhere, with the other four
weights totalling 22. -/
def nowhere : ℝ := 3/10
def scale : ℝ := (22 + nowhere)/23
def mass (d : EndingClass) : ℝ :=
  if d = .stopTheLine then nowhere / (22 + nowhere)
  else (SelectionBenefitScore.pref 0).mass () d / scale

theorem endings : (Finset.univ : Finset EndingClass) =
    {.focused,.related,.unrelated,.stopTheLine,.notYetEvaluated} := by decide

theorem massPos (d : EndingClass) : 0 < mass d := by
  cases d <;> simp (disch := decide) [mass,scale,nowhere,SelectionBenefitScore.pref,CascadeCoApplyG.classKernel,
    classPreference,terminalPreference] <;> norm_num

def preference : Fin 1 → ProbabilityKernel Unit EndingClass :=
  fun _ => finiteKernel (fun _ => mass) (fun _ d => (massPos d).le) (by
    intro _
    simp (disch := decide) [endings,Finset.sum_insert,mass,scale,nowhere,SelectionBenefitScore.pref,
      CascadeCoApplyG.classKernel,classPreference,terminalPreference]
    norm_num)

def forecast (p q : ℝ) (e : EndingClass) (b : Bool) (d : EndingClass) :=
  p * predictMass q e b d + (if d = .stopTheLine then 1-p else 0)

theorem blocked (p q : ℝ) (e : EndingClass) :
    forecast p q e false = fun d =>
      if d = .notYetEvaluated then p else if d = .stopTheLine then 1-p else 0 := by
  funext d
  cases d <;> simp [forecast,predictMass]

theorem certain (q : ℝ) (e : EndingClass) (b : Bool) :
    forecast 1 q e b = predictMass q e b := by
  funext d
  simp [forecast]

theorem forecastOne (p q : ℝ) (e : EndingClass) (b : Bool) :
    ∑ d, forecast p q e b d = 1 := by
  cases b <;> simp [forecast,predictMass,Finset.sum_add_distrib,← Finset.mul_sum]

theorem forecastNonneg {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (e : EndingClass) (b : Bool) (d : EndingClass) : 0 ≤ forecast p q e b d := by
  have a : 0 ≤ predictMass q e b d := by
    unfold predictMass
    split_ifs <;> linarith [hq.1,hq.2]
  exact add_nonneg (mul_nonneg hp.1 a) (ite_nonneg (sub_nonneg.mpr hp.2) le_rfl)

def score (C : Fin 1 → ProbabilityKernel Unit EndingClass) (p q : ℝ) (e : EndingClass)
    (b : Bool) (n : ℕ) :=
  assess C (some (forecast p q e b, n * (1/4:ℝ)))

theorem admissible (p q : ℝ) (e : EndingClass) (b : Bool) (n : ℕ) :
    score preference p q e b n = some (.ok
      ((∑ d, klTerm (forecast p q e b d) (mass d)) - n * (1/4:ℝ))) := by
  simp only [score,assess,if_pos (show ∀ d, forecast p q e b d ≠ 0 →
    0 < (preference 0).mass () d from fun d _ => massPos d)]
  rfl

theorem agreement (C : Fin 1 → ProbabilityKernel Unit EndingClass) (q : ℝ)
    (e : EndingClass) (b : Bool) (n : ℕ) :
    score C 1 q e b n = evaluate C (some (q,e,b,n)) := by
  have eq := certain q e b
  rw [score,eq]
  rfl

theorem shift (q : ℝ) (e : EndingClass) (b : Bool) (n : ℕ) (pick : e ≠ .stopTheLine) :
    score preference 1 q e b n =
      (evaluate SelectionBenefitScore.pref (some (q,e,b,n))).map
        (Except.map fun x => x + Real.log scale) := by
  have eq := certain q e b
  have term (d : EndingClass) : klTerm (forecast 1 q e b d) (mass d) =
      klTerm (predictMass q e b d) ((SelectionBenefitScore.pref 0).mass () d) +
        forecast 1 q e b d * Real.log scale := by
    rw [eq]
    by_cases zero : predictMass q e b d = 0
    · simp [zero,klTerm]
    have ne : d ≠ .stopTheLine := by
      intro h
      subst d
      exact zero (by cases b <;> simp [predictMass,pick])
    have old := SelectionBenefitScore.positive d
    have sc : 0 < scale := by norm_num [scale,nowhere]
    rw [mass,if_neg ne,klTerm,klTerm,if_neg zero,if_neg zero,
      show predictMass q e b d / ((SelectionBenefitScore.pref 0).mass () d / scale) =
        predictMass q e b d / (SelectionBenefitScore.pref 0).mass () d * scale by field_simp,
      Real.log_mul (div_ne_zero zero old.ne') sc.ne']
    ring
  rw [admissible]
  simp only [evaluate,termsOf,Option.map_some,assess,if_pos (show ∀ d, predictMass q e b d ≠ 0 →
    0 < (SelectionBenefitScore.pref 0).mass () d from fun d _ => SelectionBenefitScore.positive d)]
  simp only [term,Finset.sum_add_distrib,← Finset.sum_mul,forecastOne,one_mul,Except.map]
  congr 2
  ring

def stop := Real.log ((22 + nowhere)/3)

theorem stops (f : R20Step.Target → SelectionGOverCascades.SelectionFacts) :
    SelectionLiveInputs.stopScore f 1 preference = .ok stop ∧
    stop = SelectionLiveInputs.Example.stop + Real.log scale := by
  rw [SelectionLiveInputs.stopOne,if_pos (show 0 < (preference 0).mass () .notYetEvaluated from massPos .notYetEvaluated)]
  change Except.ok (-Real.log (mass .notYetEvaluated)) = _ ∧ _
  simp (disch := decide) [mass,stop,scale,nowhere,SelectionBenefitScore.pref,CascadeCoApplyG.classKernel,
    classPreference,terminalPreference,SelectionLiveInputs.Example.stop]
  norm_num
  rw [← Real.log_inv,← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- With the old forecast, the common offset preserves the winning keys and
the stop comparison, even when the caller supplied a draw. -/
theorem sameChoice {n : ℕ} (keys : Fin n → Key) (a : Fin n → SelectionDecision.Alternative)
    (empty : Bool) (draw : Option SelectionDraw.Draw)
    (picks : ∀ i, ∃ q e b m, keys i = some (q,e,b,m) ∧ e ≠ .stopTheLine) :
    choose keys (fun k => k.bind fun (q,e,b,m) => score preference 1 q e b m)
      a empty stop draw =
    choose keys (evaluate SelectionBenefitScore.pref) a empty SelectionLiveInputs.Example.stop draw := by
  let v := fun k : Key => k.bind fun (q,e,b,m) => score preference 1 q e b m
  let u := evaluate SelectionBenefitScore.pref
  have eq (k : Key) (hk : k ∈ classes keys) :
      value (v k) = value (u k) + Real.log scale ∧
      ∀ i : Fin n, fault (v k) i = none ∧ fault (u k) i = none := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨q,e,b,m,h,ne⟩ := picks i
    rw [h]
    have old : ∃ g, u (some (q,e,b,m)) = some (.ok g) := by
      simp only [u,evaluate,termsOf,Option.map_some,assess,if_pos (show ∀ d, predictMass q e b d ≠ 0 →
        0 < (SelectionBenefitScore.pref 0).mass () d from fun d _ => SelectionBenefitScore.positive d)]
      exact ⟨_,rfl⟩
    obtain ⟨g,hg⟩ := old
    have new : v (some (q,e,b,m)) = some (.ok (g + Real.log scale)) := by
      change score preference 1 q e b m = _
      rw [shift q e b m ne,show evaluate SelectionBenefitScore.pref (some (q,e,b,m)) = _ from hg]
      rfl
    rw [new,hg]
    exact ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
  have active : (classes keys).filter (fun k => value (v k) < stop) =
      (classes keys).filter (fun k => value (u k) < SelectionLiveInputs.Example.stop) := by
    ext k
    simp only [Finset.mem_filter]
    refine and_congr_right fun h => ?_
    rw [(eq k h).1,(stops SelectionBenefitScore.facts).2,add_lt_add_iff_right]
  let good := (classes keys).filter (fun k => value (u k) < SelectionLiveInputs.Example.stop)
  have win : good.filter (fun k => ∀ j ∈ good, value (v k) ≤ value (v j)) =
      good.filter (fun k => ∀ j ∈ good, value (u k) ≤ value (u j)) := by
    ext k
    simp only [Finset.mem_filter]
    refine and_congr_right fun h => ?_
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [(eq k (Finset.mem_filter.mp h).1).1,(eq j (Finset.mem_filter.mp hj).1).1,add_le_add_iff_right]
  have no (i : Fin n) := (eq (keys i) (Finset.mem_image_of_mem keys (Finset.mem_univ i))).2 i
  change choose keys v a empty stop draw = choose keys u a empty _ draw
  simp only [SelectionLumped.choose]
  simp only [fun i => (no i).1,fun i => (no i).2,active]
  dsimp only [good] at win
  rw [win]

/-- The unrecorded relation falls back to notYetEvaluated for the pick's
own class. Its complementary benefit mass still goes to unrelated. -/
theorem unrecorded (f : R20Step.Target) (c : R20Step.Candidate) :
    SelectionGOverCascades.pickEnding f (fun _ _ => .other 0) (some c) = .notYetEvaluated := rfl

def one (p : ℝ) := score preference p (SelectionR1.belowMass R1ThreeAxesWitness.uniform)
  .notYetEvaluated true 1

theorem compared {p : ℝ} (hp : 0 < p) (hi : p < 1) :
    one p = some (.ok (stop + (p * (3/5) * Real.log (p * (3/5)) +
      p * (2/5) * Real.log (p * (6/5)) + (1-p) * Real.log ((1-p)*10) - 1/4))) := by
  rw [one,SelectionMissionReading.priorQ,admissible,endings]
  have a : 0 < p * (3/5) := by positivity
  have b : 0 < p * (2/5) := by positivity
  have c : 0 < 1-p := sub_pos.mpr hi
  have t : 0 < (22 + nowhere)/3 := by norm_num [nowhere]
  simp (disch := decide) [forecast,predictMass,klTerm,mass,scale,nowhere,SelectionBenefitScore.pref,
    CascadeCoApplyG.classKernel,classPreference,terminalPreference,show 1-(3:ℝ)/5 = 2/5 by norm_num,
    a.ne',b.ne',c.ne']
  norm_num
  change _ = Real.log ((22 + nowhere)/3) + _
  rw [show p * (3/5) / (30/223) = p * (3/5) * ((22 + nowhere)/3) by norm_num [nowhere]; ring,
    show p * (2/5) / (10/223) = p * (6/5) * ((22 + nowhere)/3) by norm_num [nowhere]; ring,
    show (1-p) / (3/223) = (1-p)*10 * ((22 + nowhere)/3) by norm_num [nowhere]; ring,
    Real.log_mul a.ne' t.ne',Real.log_mul (by positivity) t.ne',Real.log_mul (by positivity) t.ne']
  ring

theorem freshWins : ∃ g, one (chance (belief [])) = some (.ok g) ∧ g < stop := by
  rw [initial,compared (by norm_num) (by norm_num)]
  refine ⟨_,rfl,?_⟩
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/5)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/5)
  have c := Real.log_lt_log (by norm_num : (0:ℝ) < 10/3) (by norm_num : (10:ℝ)/3 < 2^2)
  rw [Real.log_pow] at c
  norm_num at a b c ⊢
  linarith [Real.log_two_lt_d9]

/-- For a blocked pick only the two possible outcomes enter the risk. -/
theorem blockedScore {p : ℝ} (hp : 0 < p) (hi : p < 1) (q : ℝ) (e : EndingClass) (n : ℕ) :
    score preference p q e false n = some (.ok (stop + p * Real.log p +
      (1-p) * Real.log ((1-p)*10) - n * (1/4:ℝ))) := by
  rw [admissible,blocked,endings]
  have c := sub_pos.mpr hi
  have t : 0 < (22 + nowhere)/3 := by norm_num [nowhere]
  simp (disch := decide) [klTerm,mass,scale,nowhere,SelectionBenefitScore.pref,
    CascadeCoApplyG.classKernel,classPreference,terminalPreference,hp.ne',c.ne']
  norm_num
  unfold stop
  rw [show p / (30/223) = p * ((22 + nowhere)/3) by norm_num [nowhere]; ring,
    show (1-p) / (3/223) = (1-p)*10 * ((22 + nowhere)/3) by norm_num [nowhere]; ring,
    Real.log_mul hp.ne' t.ne',Real.log_mul (by positivity) t.ne']
  ring

theorem freshBlocked (q : ℝ) (e : EndingClass) (n : ℕ) (fires : 1 ≤ n) :
    ∃ g, score preference (chance (belief [])) q e false n = some (.ok g) ∧ g < stop := by
  rw [initial,blockedScore (by norm_num) (by norm_num)]
  refine ⟨_,rfl,?_⟩
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
  have b := Real.log_lt_log (by norm_num : (0:ℝ) < 10/3) (by norm_num : (10:ℝ)/3 < 2^2)
  rw [Real.log_pow] at b
  have hn : (1:ℝ) ≤ n := by exact_mod_cast fires
  norm_num at a b ⊢
  linarith [Real.log_two_lt_d9]

/-- The stop mass alone gives a sufficient lower bound for either start bit. -/
theorem failedBound (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (e : EndingClass) (ne : e ≠ .stopTheLine)
    (b : Bool) (n : ℕ) (few : n ≤ 2) :
    ∃ g, score preference (chance (belief [.recordedMismatch])) q e b n = some (.ok g) ∧ stop < g := by
  rw [mismatch,admissible]
  refine ⟨_,rfl,?_⟩
  let P := forecast (2/11) q e b
  let z := (9/11:ℝ)
  let d := z * Real.log (z / mass .stopTheLine) - z + mass .stopTheLine
  have lower (x : EndingClass) : P x - mass x + (if x = .stopTheLine then d else 0) ≤
      klTerm (P x) (mass x) := by
    by_cases h : x = .stopTheLine
    · subst x
      have m : P .stopTheLine = z := by
        cases b <;> simp (disch := decide) [P,forecast,predictMass,ne,z] <;> ring
      rw [m,if_pos rfl,klTerm,if_neg (by norm_num [z])]
      unfold d
      linarith
    rw [if_neg h,add_zero,klTerm]
    have c := massPos x
    by_cases zero : P x = 0
    · simp [zero,c.le]
    have hp : 0 < P x := lt_of_le_of_ne (forecastNonneg (by norm_num) hq e b x) (Ne.symm zero)
    have l := Real.log_le_sub_one_of_pos (div_pos c hp)
    rw [Real.log_div c.ne' hp.ne'] at l
    have mul := mul_le_mul_of_nonneg_left l hp.le
    rw [mul_sub (P x) (mass x / P x) 1,mul_one,mul_div_cancel₀ _ zero] at mul
    rw [if_neg zero,Real.log_div zero c.ne']
    linarith
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  have total : ∑ x, mass x = 1 := by
    simp (disch := decide) [endings,Finset.sum_insert,mass,scale,nowhere,SelectionBenefitScore.pref,
      CascadeCoApplyG.classKernel,classPreference,terminalPreference]
    norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,show ∑ x, P x = 1 from forecastOne _ _ _ _,
    total,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64/(669/11))
  rw [Real.log_div (by norm_num) (by norm_num), show (64:ℝ) = 2^6 by norm_num,Real.log_pow] at a
  have upper := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (223/30)/2^3)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at upper
  have hn : (n:ℝ) ≤ 2 := by exact_mod_cast few
  change stop < (∑ x, klTerm (P x) (mass x)) - _
  norm_num [d,z,mass,stop,nowhere] at H a upper ⊢
  linarith [Real.log_two_gt_d9]

theorem failedAny (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (e : EndingClass) (ne : e ≠ .stopTheLine) :
    ∃ g, score preference (chance (belief [.recordedMismatch])) q e true 1 = some (.ok g) ∧ stop < g :=
  failedBound q hq e ne true 1 (by decide)

theorem blockedComparison (q : ℝ) (e : EndingClass) (n : ℕ) (fires : 1 ≤ n) (few : n ≤ 2) :
    ∃ a b, score preference (chance (belief [])) q e false n = some (.ok a) ∧
      score preference (chance (belief [.recordedMismatch])) q e false n = some (.ok b) ∧
      a < stop ∧ stop < b := by
  obtain ⟨a,ha,lo⟩ := freshBlocked q e n fires
  obtain ⟨b,hb,hi⟩ := failedBound 0 (by norm_num) .notYetEvaluated (by decide) false n few
  rw [score,blocked] at hb
  refine ⟨a,b,ha,?_,lo,hi⟩
  rw [score,blocked]
  exact hb

theorem failedLoses : ∃ g, one (chance (belief [.recordedMismatch])) = some (.ok g) ∧ stop < g := by
  rw [one,SelectionMissionReading.priorQ]
  exact failedAny _ (by norm_num) _ (by decide)

namespace Example
open WholeClick.Example
theorem saved : readings tried = [.recordedMismatch] ∧ chance (read tried) = 2/11 := by
  have h : readings tried = [.recordedMismatch] := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  exact ⟨h,by rw [read,h,mismatch]⟩

theorem focusedAfterTyping :
    ∃ g, score preference (chance (read tried)) (5/7) .focused true 1 = some (.ok g) ∧ stop < g := by
  rw [read,saved.1]
  exact failedAny _ (by norm_num) _ (by decide)

/-- The selected policy in the click fixture really has the focused key. -/
theorem focusedKey (pending : String → Bool) (i : I m) :
    let next := SelectionRunRecord.menu {raw with pending := pending} account
    label next i = (next.reading ("a",.inl "x")).map fun b =>
      (SelectionR1.belowMass b,.focused,true,1) := by
  intro next
  have mem := List.get_mem (SelectionSurvivors.pairs m) i
  have h := List.mem_map_of_mem (f := fun z : Fin (SelectionRunRecord.cs account).length × R20Step.Target =>
    (z.1.val,z.2)) mem
  rw [pairs3, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account WholeClick.Example.shape) ((SelectionSurvivors.pairs m).get i).1
  unfold label
  dsimp only
  rw [show next.policies ((SelectionSurvivors.pairs next).get i).1 = SelectionBenefitScore.policy from p,
    show ((SelectionSurvivors.pairs next).get i).2 = 1 from (Prod.mk.inj h).2]
  change (next.reading ("a",.inl "x")).bind (fun b =>
    SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
      .focused (SelectionR1.belowMass b)) = _
  cases next.reading ("a",.inl "x") with
  | none => rfl
  | some b => rw [Option.bind_some,SelectionLumped.Example.readyShape]; rfl

/-- The saved typing supplies one pending observation in this fixture. -/
theorem focusedReading (i : I m) :
    let r := {raw with pending := (· == "a")}
    let next := SelectionRunRecord.menu r account
    (LifecycleClick.judgments tried.trail).any (fun b => decide (b.observation.verdict = .adequate)) = true ∧
    label next i = some (5/7,.focused,true,1) := by
  intro r next
  constructor
  · rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  · have os : SelectionRunRecord.obs r "a" = [true] := by decide +kernel
    rw [focusedKey]
    change ((SelectionMissionEvidence.readFor r.store (SelectionRunRecord.obs r) r.A r.promised
      "a" (.single "x")).toOption.bind SelectionMissionReading.Read.belief).map (fun b =>
        (SelectionR1.belowMass b,EndingClass.focused,true,(1:ℕ))) = _
    rw [show r.A = R1ThreeAxesWitness.pendingReading from rfl,
      SelectionMissionEvidence.singlePending _ _ _ _ _ os rfl rfl,Option.map_some,
      SelectionMissionReading.pendingQ]

/-- The click's own final store supplies the feasibility reading. -/
theorem focusedRun (i : I m) :
    let next := SelectionRunRecord.menu {raw with pending := (· == "a")} account
    WholeClick.store' i₁ misses "a" = some tried ∧
    ∃ g, (label next i).bind (fun (q,e,b,n) => score preference (chance (read tried)) q e b n) =
      some (.ok g) ∧ stop < g := by
  intro next
  refine ⟨?_,?_⟩
  · have finish : (WholeClick.step (LifecycleClick.first x q) (LifecycleClick.seen x)
        (.attemptFill "initial") bad).after = tried := by
      rw [tried,LifecycleClick.click,(LifecycleClick.run_two x q).2.2.2.2.1.1]
      rfl
    rw [WholeClick.store',failedRun.1]
    simp [WholeClick.storeAt,WholeClick.saveMoves,WholeClick.plannedLength,finish]
  · rw [(focusedReading i).2,Option.bind_some]
    exact focusedAfterTyping

theorem comparison :
    ∃ a b, one (chance (read (LifecycleClick.resume x none))) = some (.ok a) ∧
      one (chance (read tried)) = some (.ok b) ∧ a < stop ∧ stop < b := by
  obtain ⟨a,ha,lo⟩ := freshWins
  obtain ⟨b,hb,hi⟩ := failedLoses
  exact ⟨a,b,ha,by rw [read,saved.1]; exact hb,lo,hi⟩

def decision (p : ℝ) (a : SelectionDecision.Alternative) :=
  choose (fun _ : Fin 1 => some (3/5,.notYetEvaluated,true,1))
    (fun _ => one p) (fun _ => a) false stop none

theorem sole (a : SelectionDecision.Alternative) (p g : ℝ) (h : one p = some (.ok g)) :
    decision p a = if g < stop then .ok (.chosen a {0} {a} none) else .ok .stopEpoch := by
  by_cases lt : g < stop <;>
    simp [decision,SelectionLumped.choose,h,classes,fault,value,Except.toOption,lt,SelectionDecision.drawAt,members]

theorem nextChoice (a : SelectionDecision.Alternative) :
    decision (chance (read (LifecycleClick.resume x none))) a = .ok (.chosen a {0} {a} none) ∧
    decision (chance (read tried)) a = .ok .stopEpoch := by
  obtain ⟨g,h,b,c,lo,hi⟩ := comparison
  rw [sole a _ _ b,sole a _ _ c,if_pos lo,if_neg hi.not_gt]
  exact ⟨rfl,rfl⟩
end Example
end
end DarkTower.WarMachine.SelectionFeasibility
