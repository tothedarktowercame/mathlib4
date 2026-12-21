import DarkTower.AIF.RunRecord

/-!
# A second worked record: two policies, one action, a step with nothing received

Diagram queue DQ11 (claude-11, whistle r34 Q4). `RunRecord.Smallest` shows
that the clauses of a trial record can hold together. This record is the next
size up and exercises what the smallest cannot: two policies, a posterior
that is not a point, an action, something handed down, the chain between two
steps, a step that receives nothing, learning over both steps, and the stop.

One state, one outcome, two actions, two policies (policy `p` takes action
`p`), one planned action, so steps 0 and 1. Every probability is 1, so `F`
and `G` are 0 for both policies, the posterior and the prior over policies
are one half each, and the precision equation holds at the starting
temperature. Step 0 receives the outcome; step 1 receives nothing.

* `step0_valid`: step 0 is a valid step for an outcome received.
* `step1_valid`: step 1 is a valid stop step for nothing received: no
  logarithm of evidence, `F` unchanged.
* `valid`: the trial record is valid at tolerance 0. The habit grows by one
  half for each policy; the likelihood and preference counts grow by 1, from
  step 0 only, since nothing was received at step 1.
* `not_valid_of_counting_nothing`: the same record with the preference count
  grown by 2, as if the step with nothing received had counted, is not valid.

It does not show that a run of `Turn` has a valid record.
-/

namespace DarkTower.AIF.TwoPolicies

open scoped BigOperators

/-- Fields common to both steps. -/
noncomputable def base (t : Fin 2) : StepRecord 2 1 1 2 1 where
  step := t
  A := fun _ _ => 1
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  beta0 := 1
  policy := fun p _ => p
  obs := 0
  priorUnder := fun _ => some fun _ => 1
  FBefore := fun _ => some 0
  logEvidence := fun _ => if t = 0 then some 0 else none
  belief := fun _ => some fun _ => 1
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some (Real.log (1 / 2))
  posterior := fun _ => 1 / 2
  logPrior := fun _ => some (Real.log (1 / 2))
  policyPrior := fun _ => 1 / 2
  beta := 1
  stateEstimate := fun _ => 1
  action := if t = 0 then some 0 else none
  handedDown := if t = 0 then some fun _ => 1 else none
  handedFirst := if t = 0 then some fun _ => 1 else none

theorem predState_one (t : Fin 2) (p : Fin 2) :
    ∀ k s, (base t).predState p (fun _ => 1) k s = 1 := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    unfold StepRecord.predState
    split_ifs
    · simp only [ih]
      simp [base]
    · exact ih s

theorem predOutcome_one (t : Fin 2) (p : Fin 2) (k : ℕ) (o : Fin 1) :
    (base t).predOutcome p (fun _ => 1) k o = 1 := by
  simp only [StepRecord.predOutcome, predState_one]
  simp [base]

theorem model (t : Fin 2) : (base t).ModelValid 0 := by
  refine ⟨fun s => ?_, fun u s => ?_, ?_, fun o s => ?_⟩ <;> simp [IsDist, base]

theorem preference (t : Fin 2) : (base t).PreferenceValid 0 :=
  fun τ => by simp [IsDist, base]

theorem g (t : Fin 2) : (base t).GValid 0 where
  risk_eq := fun p b hb => by
    simp only [base, Option.some.injEq] at hb
    subst hb
    simp only [StepRecord.riskOf, predOutcome_one]
    simp [base]
  ambiguity_eq := fun p b hb => by
    simp only [base, Option.some.injEq] at hb
    subst hb
    simp only [StepRecord.ambiguityOf, predState_one]
    simp [base]
  novelty_eq := fun p b hb => by
    simp only [base, Option.some.injEq] at hb
    subst hb
    simp only [StepRecord.noveltyOf, predState_one]
    simp [base]
  sum_eq := fun p _ => by simp [base]
  novelty_zero := fun _ _ _ => rfl
  ambiguity_zero := fun _ _ _ => rfl

theorem posterior (t : Fin 2) : (base t).PosteriorValid 0 where
  beta0_pos := by simp [base]
  beta_pos := by simp [base]
  habit_nonneg := fun _ => by simp [base]
  posterior_dist := by
    refine ⟨fun _ => by simp [base], ?_⟩
    simp [base]
  prior_dist := by
    refine ⟨fun _ => by simp [base], ?_⟩
    simp [base]
  logPosterior_iff := fun _ => by simp [StepRecord.Live, base]
  logPrior_iff := fun _ => by simp [StepRecord.Live, base]
  posterior_none := fun _ h => by simp [base] at h
  prior_none := fun _ h => by simp [base] at h
  posterior_exp := fun p l h => by
    simp only [base, Option.some.injEq] at h
    subst h
    have : Real.exp (Real.log (1 / 2)) = 1 / 2 := Real.exp_log (by norm_num)
    simp only [sub_zero, add_zero, this, base]
    exact ⟨le_rfl, le_rfl⟩
  prior_exp := fun p l h => by
    simp only [base, Option.some.injEq] at h
    subst h
    have : Real.exp (Real.log (1 / 2)) = 1 / 2 := Real.exp_log (by norm_num)
    simp only [sub_zero, add_zero, this, base]
    exact ⟨le_rfl, le_rfl⟩
  posterior_odds := fun p q lp lq fp fq h1 h2 h3 h4 => by
    simp only [base, Option.some.injEq] at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4
    simp [StepRecord.score, base]
  prior_odds := fun p q lp lq h1 h2 => by
    simp only [base, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [StepRecord.score, base]
  precision := by simp [base]

theorem estimate (t : Fin 2) (s : Fin 1) :
    |(base t).stateEstimate s - ∑ p, (base t).posterior p * (base t).beliefMass p s| ≤ 0 := by
  simp [base, StepRecord.beliefMass]

/-- Step 0 is a valid step for the outcome received. -/
theorem step0_valid : (base 0).ValidRcv (.said 0) 0 where
  model := model 0
  preference := preference 0
  belief := by
    show (base 0).BeliefValidWith (fun s => (base 0).A s 0) 0
    refine
      { first := fun _ _ => ⟨rfl, rfl⟩
        prior_iff := fun _ => by simp [base]
        prior_dist := ?_
        belief_iff := fun _ => by simp [base, StepRecord.evidenceWith]
        belief_dist := ?_
        bayes := ?_
        zero_iff := ?_
        F_iff := fun _ => by simp [base]
        logEvidence_iff := fun _ => by simp [base]
        logEvidence_eq := ?_
        F_eq := ?_ }
    · intro p pr h
      simp only [base, Option.some.injEq] at h
      subst h
      simp [IsDist]
    · intro p b h
      simp only [base, Option.some.injEq] at h
      subst h
      simp [IsDist]
    · intro p pr b h1 h2 s
      simp only [base, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp [StepRecord.evidenceWith, base]
    · intro p pr b h1 h2 s
      simp only [base, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp [base]
    · intro p pr l h1 h2
      simp only [base, Option.some.injEq, if_true] at h1 h2
      subst h1; subst h2
      simp [StepRecord.evidenceWith, base]
    · intro p f fb l h1 h2 h3
      simp only [base, Option.some.injEq, if_true] at h1 h2 h3
      subst h1; subst h2; subst h3
      simp
  g := g 0
  posterior := posterior 0
  action :=
    { estimate := estimate 0
      action_iff := by simp [base]
      most := fun h a _ u => by
        have hmass : ∀ v : Fin 2, (base 0).actionMass h v = 1 / 2 := by
          intro v
          simp only [StepRecord.actionMass, base, Fin.sum_univ_two]
          fin_cases v <;> simp
        rw [hmass, hmass]
        norm_num }
  handedDown :=
    { handed_iff := by simp [base]
      handed_eq := fun h d hd o => by
        simp only [base, if_true, Option.some.injEq] at hd
        subst hd
        simp [StepRecord.predictedNext, StepRecord.beliefMass, base]
      first_iff := by simp [base]
      first_eq := fun d hd o => by
        simp only [base, if_true, Option.some.injEq] at hd
        subst hd
        simp [base] }
  obs_said := fun o _ => Subsingleton.elim _ _

/-- Step 1 is a valid stop step for nothing received. -/
theorem step1_valid : (base 1).ValidAtStop .nothing 0 where
  model := model 1
  preference := preference 1
  belief := by
    show (base 1).BeliefValidNothing 0
    exact
      { first := fun h => absurd h (by simp [base])
        prior_iff := fun _ => by simp [base]
        prior_dist := fun p pr h => by
          simp only [base, Option.some.injEq] at h
          subst h
          simp [IsDist]
        belief_eq := fun _ => rfl
        logEvidence_absent := fun _ => by simp [base]
        F_eq := fun _ => rfl }
  g := g 1
  posterior := posterior 1
  estimate := estimate 1
  no_action := by simp [base]
  nothing_handed := by simp [base]
  obs_said := fun o h => by cases h

/-- The trial record; the preference count after learning is a parameter. -/
noncomputable def wholeCounts (cAfter : ℝ) : WholeCounts 1 1 where
  aBefore := fun _ _ => 1
  aAfter := fun _ _ => 2
  cBefore := fun _ => 1
  cAfter := fun _ => cAfter

noncomputable def trial (cAfter : ℝ) : TrialRecord 2 1 1 2 1 where
  stop := 1
  step := fun t => some (base t)
  rcv := fun t => if t = 0 then some (.said 0) else some .nothing
  smoothed := fun _ => some fun _ => 1
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 1
  testBound := 0
  wholeCounts := some (wholeCounts cAfter)
  dBefore := fun _ => 1
  dAfter := fun _ => 2
  eBefore := fun _ => 1
  eAfter := fun _ => 3 / 2
  dHanded := none

theorem vecAt_zero (c : ℝ) (o : Fin 1) : (trial c).vecAt 0 o = 1 := by
  have : o = 0 := Subsingleton.elim _ _
  simp [TrialRecord.vecAt, trial, Rcv.vec, this]

theorem vecAt_one (c : ℝ) (o : Fin 1) : (trial c).vecAt 1 o = 0 := by
  simp [TrialRecord.vecAt, trial, Rcv.vec]

theorem smoothedAt_trial (c : ℝ) (t : Fin 2) (s : Fin 1) : (trial c).smoothedAt t s = 1 := by
  simp [TrialRecord.smoothedAt, trial]

/-- **The record is valid**, at tolerance 0. -/
theorem valid : (trial 2).Valid 0 where
  step_iff := fun t => by
    simp only [trial, Option.isSome_some, true_iff]
    exact Fin.le_last t
  rcv_iff := fun t => by
    have : t ≤ (1 : Fin 2) := Fin.le_last t
    fin_cases t <;> simp [trial]
  smoothed_iff := fun t => by
    simp only [trial, Option.isSome_some, true_iff]
    exact Fin.le_last t
  index := fun t r h => by
    simp only [trial, Option.some.injEq] at h
    subst h
    rfl
  same := fun t t' r r' h h' => by
    simp only [trial, Option.some.injEq] at h h'
    subst h; subst h'
    simp [base]
  before := fun t r rc ht hr hrc => by
    have ht0 : t = 0 := by
      fin_cases t
      · rfl
      · exact absurd ht (by simp [trial])
    subst ht0
    simp only [trial, Option.some.injEq, if_true] at hr hrc
    subst hr; subst hrc
    exact step0_valid
  atStop := fun r rc hr hrc => by
    simp only [trial, Option.some.injEq] at hr hrc
    subst hr
    have : rc = .nothing := by
      have h1 : ((1 : Fin 2) = 0) = False := by simp
      simp only [h1, if_false, Option.some.injEq] at hrc
      exact hrc.symm
    subst this
    exact step1_valid
  chain_none := fun t ht r r' hr hr' p hb => by
    simp only [trial, Option.some.injEq] at hr
    subst hr
    simp [base] at hb
  chain_some := fun t ht r r' hr hr' p b hb => by
    simp only [trial, Option.some.injEq] at hr hr'
    subst hr; subst hr'
    simp only [base, Option.some.injEq] at hb
    subst hb
    exact ⟨fun _ => 1, rfl, fun s' => by simp [base]⟩
  chain_F := fun t ht r r' hr hr' p => by
    simp only [trial, Option.some.injEq] at hr hr'
    subst hr; subst hr'
    rfl
  whole_present := ⟨wholeCounts 2, rfl⟩
  counts_pos := fun whole hw => by
    have : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp [trial, wholeCounts]
  model_A := fun whole hw t r h s o => by
    have : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, base, wholeCounts]
  model_C := fun whole hw t r h τ o => by
    have : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, base, wholeCounts]
  handed_D := fun d h => by cases h
  model_D := fun _ t r h s => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, base]
  model_E := fun t r h p => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, base]
  eta_nonneg := by simp [trial]
  omega_rate := by simp [trial]
  smoothed_dist := fun t x h => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [IsDist]
  smoothed_stop := fun r x h hx s => by
    simp only [trial, Option.some.injEq] at h hx
    subst h
    subst hx
    simp [base]
  learn_a := fun whole hw s o => by
    have : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    rw [Fin.sum_univ_two, vecAt_zero, vecAt_one, smoothedAt_trial, smoothedAt_trial]
    simp [trial, wholeCounts]
    norm_num
  learn_c := fun whole hw o => by
    have : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    rw [Fin.sum_univ_two, vecAt_zero, vecAt_one]
    simp [trial, wholeCounts]
    norm_num
  learn_d := fun s => by
    rw [smoothedAt_trial]
    simp [trial]
    norm_num
  learn_e := fun r h p => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, base]
    norm_num
  test_iff := fun t => by
    simp only [trial, Option.isSome_some, true_iff]
    exact Fin.le_last t
  test_met := fun h => absurd h (by simp [trial])
  test_not_before := fun t v ht hv => by
    simp only [trial, Option.some.injEq] at hv
    subst hv
    simp [trial]

/-- **Counting the step with nothing received is refused**: with the
preference count grown by 2 the record is not valid. -/
theorem not_valid_of_counting_nothing : ¬ (trial 3).Valid 0 := by
  intro h
  have hc := h.learn_c (wholeCounts 3) rfl 0
  rw [Fin.sum_univ_two, vecAt_zero, vecAt_one] at hc
  simp [trial, wholeCounts] at hc
  norm_num at hc

end DarkTower.AIF.TwoPolicies
