import DarkTower.AIF.RationalCheckKinds
import DarkTower.AIF.RationalCarryRounded

/-!
# Carrying likelihood precision between rational records

`checkKinds` checks each run separately. Here the exact carry uses the same
counts, settings and prior rates as `TrialRecord.KindsCarries`. The rounded
carry rounds the four families of counts up. It can also round the active
rates up, by the same grid, or keep them exact. Muted rates stay exact.

Rounding changes the next run's inputs. The first run's settled equation
still uses its own rate and floor. Even with no forgetting, the reciprocal
of a rounded rate need not give the precision just inferred. The rounded
carry need not be an exact carry. Neither carry checks a run in isolation.

For one kind the two index maps preserve the outcome order. A point enters
through a soft receipt. The kernel logarithms are checked by the run check.
There is no receipt for "could not say" in `QRcv`.
-/

namespace DarkTower.AIF

variable {nK nS nO nP nU H : ℕ} {nOk : Fin nK → ℕ}
variable {P P' : QTrialPrecision nK} {k k' : QKindTables nK nOk nS nO}
variable {R R' : QTrialRecord nP nS nO nU H} {kc kc' : QKindCountTables nK nOk nS}

/-- The first trial starts with the first rate of each kind. -/
def QPrecisionFirst (P : QTrialPrecision nK) (k : QKindTables nK nOk nS nO) : Prop :=
  ∀ m, k.rate0 m = P.rate1 m

instance (P : QTrialPrecision nK) (k : QKindTables nK nOk nS nO) :
    Decidable (QPrecisionFirst P k) := by
  unfold QPrecisionFirst
  infer_instance

theorem QPrecisionFirst.sound (h : QPrecisionFirst P k) : P.toReal.First k.toReal :=
  fun m => congrArg (fun q : ℚ => (q : ℝ)) (h m)

/-- The next trial takes the recorded next rate without changing the settings. -/
def QPrecisionFollows (P P' : QTrialPrecision nK) (k k' : QKindTables nK nOk nS nO) : Prop :=
  (∀ m, k'.rate0 m = P.next m) ∧ P'.rate1 = P.rate1 ∧
    P'.omega = P.omega ∧ P'.floor = P.floor ∧ k'.muted = k.muted

instance (P P' : QTrialPrecision nK) (k k' : QKindTables nK nOk nS nO) :
    Decidable (QPrecisionFollows P P' k k') := by
  unfold QPrecisionFollows
  infer_instance

theorem QPrecisionFollows.sound (h : QPrecisionFollows P P' k k') :
    P.toReal.Follows P'.toReal k.toReal k'.toReal := by
  rcases h with ⟨hr, h1, ho, hf, hm⟩
  exact ⟨fun m => congrArg (fun q : ℚ => (q : ℝ)) (hr m),
    congrArg (fun v => fun m => (v m : ℝ)) h1,
    congrArg (fun q : ℚ => (q : ℝ)) ho, congrArg (fun q : ℚ => (q : ℝ)) hf, hm⟩

/-- Count learning and stopping settings shared by both carries. -/
def QKindsSettings (R R' : QTrialRecord nP nS nO nU H) : Prop :=
  (R'.etaA = R.etaA ∧ R'.etaC = R.etaC ∧ R'.etaE = R.etaE) ∧
  (R'.omegaA = R.omegaA ∧ R'.omegaC = R.omegaC ∧
    R'.omegaD = R.omegaD ∧ R'.omegaE = R.omegaE) ∧ R'.testBound = R.testBound

instance (R R' : QTrialRecord nP nS nO nU H) : Decidable (QKindsSettings R R') := by
  unfold QKindsSettings
  infer_instance

/-- Exact hand-over of per-kind counts, shared counts and precision. -/
def QKindsCarries (R R' : QTrialRecord nP nS nO nU H) (kc kc' : QKindCountTables nK nOk nS)
    (P P' : QTrialPrecision nK) (k k' : QKindTables nK nOk nS nO) : Prop :=
  kc'.aBefore = kc.aAfter ∧ kc'.cBefore = kc.cAfter ∧
  R'.dBefore = R.dAfter ∧ R'.eBefore = R.eAfter ∧
  QKindsSettings R R' ∧ QPrecisionFollows P P' k k'

instance (R R' : QTrialRecord nP nS nO nU H) (kc kc' : QKindCountTables nK nOk nS)
    (P P' : QTrialPrecision nK) (k k' : QKindTables nK nOk nS nO) :
    Decidable (QKindsCarries R R' kc kc' P P' k k') := by
  unfold QKindsCarries
  infer_instance

theorem QKindsCarries.sound (h : QKindsCarries R R' kc kc' P P' k k') :
    R.toReal.KindsCarries R'.toReal kc.toReal kc'.toReal P.toReal P'.toReal
      k.toReal k'.toReal := by
  rcases h with ⟨ha, hc, hd, he, ⟨⟨ha', hc', he'⟩, ⟨hA, hC, hD, hE⟩, ht⟩, hp⟩
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, hp.sound⟩
  · simp only [QKindCountTables.toReal, ha]
  · simp only [QKindCountTables.toReal, hc]
  · simp only [QTrialRecord.toReal, hd]
  · simp only [QTrialRecord.toReal, he]
  · simp only [QTrialRecord.toReal, ha', hc', he', hA, hC, hD, hE, ht, and_self]

/-- At the boundary the two runs must agree on whether precision is learned.
Two absent precision records leave the ordinary carry to its own checker. -/
def QPrecisionMode (left right : Option (QTrialPrecision nK)) : Prop :=
  left.isSome = right.isSome

instance (left right : Option (QTrialPrecision nK)) : Decidable (QPrecisionMode left right) := by
  unfold QPrecisionMode
  infer_instance

theorem QPrecisionMode.mixed (P : QTrialPrecision nK) :
    ¬ QPrecisionMode (some P) none ∧ ¬ QPrecisionMode none (some P) := by
  simp [QPrecisionMode]

/-- Only active rates can be rounded, and only if rounding rates is selected. -/
def QPrecisionFollowsRounded (p : ℕ) (roundRate : Bool) (P P' : QTrialPrecision nK)
    (k k' : QKindTables nK nOk nS nO) : Prop :=
  (∀ m, k'.rate0 m = if roundRate && !k.muted m then roundUp p (P.next m) else P.next m) ∧
  P'.rate1 = P.rate1 ∧ P'.omega = P.omega ∧ P'.floor = P.floor ∧ k'.muted = k.muted

instance (p : ℕ) (roundRate : Bool) (P P' : QTrialPrecision nK)
    (k k' : QKindTables nK nOk nS nO) : Decidable (QPrecisionFollowsRounded p roundRate P P' k k') := by
  unfold QPrecisionFollowsRounded
  infer_instance

variable {p : ℕ} {roundRate : Bool}

theorem QPrecisionFollowsRounded.exactRate (h : QPrecisionFollowsRounded p false P P' k k') :
    QPrecisionFollows P P' k k' := by
  simpa [QPrecisionFollowsRounded, QPrecisionFollows] using h

theorem QPrecisionFollowsRounded.mutedRate (h : QPrecisionFollowsRounded p roundRate P P' k k')
    (m : Fin nK) (hm : k.muted m = true) : k'.rate0 m = P.next m := by
  simpa [hm] using h.1 m

theorem QPrecisionFollowsRounded.close (h : QPrecisionFollowsRounded p roundRate P P' k k')
    (m : Fin nK) : 0 ≤ k'.rate0 m - P.next m ∧ k'.rate0 m - P.next m < 1 / (2 : ℚ) ^ p := by
  rw [h.1 m]
  split
  · exact ⟨sub_nonneg.mpr (le_roundUp p _), roundUp_sub_lt p _⟩
  · rw [sub_self]
    exact ⟨le_rfl, by positivity⟩

/-- An active rate already at or above the floor stays there. With a
tolerant check the producer can store the floored mixture itself as next. -/
theorem QPrecisionFollowsRounded.floor (h : QPrecisionFollowsRounded p roundRate P P' k k')
    (m : Fin nK) (hf : P.floor ≤ P.next m) : P'.floor ≤ k'.rate0 m := by
  rw [h.2.2.2.1]
  exact hf.trans (sub_nonneg.mp (h.close m).1)

/-- The first trial keeps its own fixed-point residual. With exact settlement
and no forgetting, a strict upward rounding makes the new reciprocal smaller. -/
theorem QPrecisionFollowsRounded.reciprocal (h : QPrecisionFollowsRounded p roundRate P P' k k')
    (m : Fin nK) (hz : 0 < P.zeta m) (hnext : P.zeta m * P.next m = 1) :
    1 / k'.rate0 m ≤ P.zeta m ∧
      (1 / k'.rate0 m = P.zeta m ↔ k'.rate0 m = P.next m) := by
  have hn : 0 < P.next m := pos_of_mul_pos_right (by rw [hnext]; exact zero_lt_one) hz.le
  have hl := sub_nonneg.mp (h.close m).1
  have hp := hn.trans_le hl
  have he : 1 / P.next m = P.zeta m := (div_eq_iff hn.ne').mpr hnext.symm
  rw [← he]
  exact ⟨one_div_le_one_div_of_le hn hl, by simp⟩

/-- At zero tolerance the run check supplies the floor and, with no
forgetting, the reciprocal identity for the first run. -/
theorem QPrecisionFollowsRounded.fromExact
    (h : QPrecisionFollowsRounded p roundRate P P' k k')
    {kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)}
    {cert : QPrecisionCert nK nOk nS} {δ δl B : ℚ} {n : ℕ}
    (hv : QPrecision P k R kt cert δ δl B n 0) (m : Fin nK) (hm : k.muted m = false) :
    P'.floor ≤ k'.rate0 m ∧
      (P.omega = 1 → 1 / k'.rate0 m ≤ P.zeta m ∧
        (1 / k'.rate0 m = P.zeta m ↔ k'.rate0 m = P.next m)) := by
  have hr : P.toReal.Valid k.toReal R.toReal
      (fun t => (kt t).map QKindTables.toReal) 0 := by simpa using hv.sound
  have hf := hr.floor_le_next hm
  have hp := hr.zeta_pos hm
  refine ⟨h.floor m ?_, fun ho => h.reciprocal m ?_ ?_⟩
  · change (P.floor : ℝ) ≤ (P.next m : ℝ) at hf
    exact_mod_cast hf
  · change 0 < (P.zeta m : ℝ) at hp
    exact_mod_cast hp
  · have he := hr.zeta_mul_next (show (P.omega : ℝ) = 1 by exact_mod_cast ho) hm
    change (P.zeta m : ℝ) * (P.next m : ℝ) = 1 at he
    exact_mod_cast he

/-- Round all learned counts up. The precision and the count settings
are checked separately, as on the exact carry. -/
def QKindsCarriesRounded (p : ℕ) (roundRate : Bool) (R R' : QTrialRecord nP nS nO nU H)
    (kc kc' : QKindCountTables nK nOk nS) (P P' : QTrialPrecision nK)
    (k k' : QKindTables nK nOk nS nO) : Prop :=
  (∀ m s a, kc'.aBefore m s a = roundUp p (kc.aAfter m s a)) ∧
  (∀ m a, kc'.cBefore m a = roundUp p (kc.cAfter m a)) ∧
  (∀ s, R'.dBefore s = roundUp p (R.dAfter s)) ∧
  (∀ i, R'.eBefore i = roundUp p (R.eAfter i)) ∧
  QKindsSettings R R' ∧ QPrecisionFollowsRounded p roundRate P P' k k'

instance (p : ℕ) (roundRate : Bool) (R R' : QTrialRecord nP nS nO nU H)
    (kc kc' : QKindCountTables nK nOk nS) (P P' : QTrialPrecision nK)
    (k k' : QKindTables nK nOk nS nO) : Decidable (QKindsCarriesRounded p roundRate R R' kc kc' P P' k k') := by
  unfold QKindsCarriesRounded
  infer_instance

theorem QKindsCarriesRounded.close (h : QKindsCarriesRounded p roundRate R R' kc kc' P P' k k') :
    (∀ m s a, 0 ≤ kc'.aBefore m s a - kc.aAfter m s a ∧
      kc'.aBefore m s a - kc.aAfter m s a < 1 / (2 : ℚ) ^ p) ∧
    (∀ m a, 0 ≤ kc'.cBefore m a - kc.cAfter m a ∧
      kc'.cBefore m a - kc.cAfter m a < 1 / (2 : ℚ) ^ p) ∧
    (∀ s, 0 ≤ R'.dBefore s - R.dAfter s ∧ R'.dBefore s - R.dAfter s < 1 / (2 : ℚ) ^ p) ∧
    (∀ i, 0 ≤ R'.eBefore i - R.eAfter i ∧ R'.eBefore i - R.eAfter i < 1 / (2 : ℚ) ^ p) := by
  have bound (q : ℚ) : 0 ≤ roundUp p q - q ∧ roundUp p q - q < 1 / (2 : ℚ) ^ p :=
    ⟨sub_nonneg.mpr (le_roundUp p q), roundUp_sub_lt p q⟩
  rcases h with ⟨ha, hc, hd, he, -⟩
  exact ⟨fun m s a => by rw [ha]; exact bound _,
    fun m a => by rw [hc]; exact bound _,
    fun s => by rw [hd]; exact bound _,
    fun i => by rw [he]; exact bound _⟩

theorem QKindsCarriesRounded.pos (h : QKindsCarriesRounded p roundRate R R' kc kc' P P' k k') :
    (∀ m s a, 0 < kc.aAfter m s a → 0 < kc'.aBefore m s a) ∧
    (∀ m a, 0 < kc.cAfter m a → 0 < kc'.cBefore m a) ∧
    (∀ s, 0 < R.dAfter s → 0 < R'.dBefore s) ∧
    (∀ i, 0 < R.eAfter i → 0 < R'.eBefore i) := by
  rcases h with ⟨ha, hc, hd, he, -⟩
  exact ⟨fun m s a h => by rw [ha]; exact roundUp_pos p h,
    fun m a h => by rw [hc]; exact roundUp_pos p h,
    fun s h => by rw [hd]; exact roundUp_pos p h,
    fun i h => by rw [he]; exact roundUp_pos p h⟩

theorem QKindsCarriesRounded.e_zero (h : QKindsCarriesRounded p roundRate R R' kc kc' P P' k k')
    (i : Fin nP) (hi : R.eAfter i = 0) : R'.eBefore i = 0 := by
  rw [h.2.2.2.1, hi, roundUp_zero]

/-- The order on the single list of outcomes is used for both indices. -/
def oneTagged (nO : ℕ) : Fin nO ≃ Σ _ : Fin 1, Fin nO where
  toFun i := ⟨0, i⟩
  invFun x := x.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨m, i⟩
    rw [Subsingleton.elim m 0]

def oneWhole (nO : ℕ) : Fin nO ≃ (Fin 1 → Fin nO) where
  toFun i := fun _ => i
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun m => congrArg f (Subsingleton.elim 0 m)

theorem oneIndices (i : Fin nO) (m : Fin 1) :
    (oneTagged nO i).1 = 0 ∧ (oneTagged nO i).2 = i ∧
    oneWhole nO i m = i ∧ (oneWhole nO).symm (fun _ => i) = i :=
  ⟨rfl, rfl, rfl, rfl⟩

def onePoint (o : Fin nO) (a : Fin nO) : ℚ := if a = o then 1 else 0

/-- A point reading on a single list. The prior and settled exponents
belong to different tables. Here z is the prior exponent. -/
def oneTable (A Az : Fin nS → Fin nO → ℚ) (C : Fin nO → ℚ)
    (z rate0 : ℚ) (muted : Bool) (o : Fin nO) : QKindTables 1 (fun _ => nO) nS nO where
  nΩ := nO
  tagged := oneTagged nO
  whole := oneWhole nO
  Ak := fun _ => A
  Az := fun _ => Az
  Ck := fun _ => C
  zeta := fun _ => z
  rate0 := fun _ => rate0
  muted := fun _ => muted
  rcvK := fun _ => true
  obsK := fun _ => o
  vecK := fun _ => onePoint o

def oneReceipt (Az logK : Fin nS → Fin nO → ℚ) (o : Fin nO) : QRcv nS nO :=
  .soft nO Az logK (onePoint o) (fun s => Az s o) (onePoint o)

theorem onePointInput (A Az logK : Fin nS → Fin nO → ℚ) (C : Fin nO → ℚ)
    (z rate0 : ℚ) (muted : Bool) (o : Fin nO) {δ : ℚ} (hδ : 0 ≤ δ) :
    QInputAt (oneTable A Az C z rate0 muted o) (oneReceipt Az logK o) δ ∧
    QVectors (oneTable A Az C z rate0 muted o) ∧
    (oneTable A Az C z rate0 muted o).QPoints := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · simp [QInputAt, oneTable, oneReceipt, oneTagged, oneWhole, onePoint]
    refine ⟨fun s i => ?_, fun _ => rfl⟩
    change |Az s i - Az s i| ≤ δ
    simpa using hδ
  · simp [QVectors, oneTable, onePoint]
    intro a
    split <;> norm_num

/-- A received kind needs a soft receipt. Neither an absent receipt nor
a bare outcome can stand in for one. -/
theorem receivedNeedsSoft (rc : Option (QRcv nS nO)) (δ : ℚ)
    (h : QInputStored k rc δ) :
    ∃ n K logK ξ lik ℓ, rc = some (.soft n K logK ξ lik ℓ) := by
  cases rc with
  | none => exact False.elim h
  | some r =>
    cases r with
    | said => exact False.elim h
    | nothing => exact False.elim h
    | soft n K logK ξ lik ℓ => exact ⟨n, K, logK, ξ, lik, ℓ, rfl⟩

theorem absentRefused (r : QStepRecord nP nS nO nU H) (δ : ℚ)
    (h : ∃ m, k.rcvK m = true) : ¬ QInputOpt (some k) (some r) none δ :=
  fun hin => hin h

namespace QKindsCarryExample

/-! Two steps, one state, two equally likely outcomes, one policy. Each
outcome occurs once. The examples check the hand-over and input clauses,
leaving the full run and its logarithm certificates to the run checker. -/

abbrev uniform : Fin 1 → Fin 2 → ℚ := fun _ _ => 1 / 2
abbrev logs : Fin 1 → Fin 2 → ℚ := fun _ _ => -693 / 1000

def step (d : ℚ) (t : Fin 2) : QStepRecord 1 1 2 1 1 where
  step := t
  A := uniform
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ _ => 1 / 2
  E := fun _ => ⟨d, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := t
  priorUnder := fun _ => some (fun _ => 1)
  FBefore := fun _ => some (if t = 0 then 0 else 693 / 1000)
  logEvidence := fun _ => some (-693 / 1000)
  belief := fun _ => some (fun _ => 1)
  F := fun _ => ⟨some (if t = 0 then 693 / 1000 else 1386 / 1000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨if t = 0 then 693 / 1000 else 0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => if t = 0 then 693 / 1000 else 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := fun _ => 1
  action := if t = 0 then some 0 else none
  handedDown := if t = 0 then some (fun _ => 1) else none
  handedFirst := if t = 0 then some (fun _ => 1) else none

def run (d : ℚ) : QTrialRecord 1 1 2 1 1 where
  stop := 1
  step := fun t => some (step d t)
  rcv := fun t => some (oneReceipt uniform logs t)
  logs := fun _ => ⟨logs, fun _ _ => -693 / 1000, fun _ _ _ => -693 / 1000⟩
  smoothed := fun _ => some (fun _ => 1)
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1 / 3
  omegaE := 1 / 3
  testValue := fun t => some (if t = 0 then 1 else 0)
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => d
  dAfter := fun _ => 1 + d / 3
  eBefore := fun _ => d
  eAfter := fun _ => 1 + d / 3
  dHanded := none

def counts (a : ℚ) : QKindCountTables 1 (fun _ => 2) 1 where
  aBefore := fun _ _ _ => a
  aAfter := fun _ _ _ => a + 1
  cBefore := fun _ _ => a
  cAfter := fun _ _ => a + 1

def table (r : ℚ) (t : Fin 2) :=
  oneTable uniform uniform (fun _ => 1 / 2) (1 / r) r false t

def precision (r : ℚ) : QTrialPrecision 1 where
  zeta := fun _ => 1 / r
  rate := fun _ => r
  floor := 1 / 2
  rate1 := fun _ => 4 / 3
  omega := 1
  next := fun _ => r

abbrev first := precision (4 / 3)
abbrev initial := table (4 / 3) 0
abbrev firstCounts := counts (1 / 3)

theorem starts : QPrecisionFirst first initial := by decide +kernel

theorem reads : ∀ t, QInputStored (table (4 / 3) t) ((run 1).rcv t) 0 := by
  decide +kernel

theorem exactCarry :
    QKindsCarries (run 1) (run (4 / 3)) firstCounts (counts (4 / 3))
      first first initial initial := by decide +kernel

theorem roundedCounts :
    QKindsCarriesRounded 1 false (run 1) (run (3 / 2)) firstCounts (counts (3 / 2))
      first first initial initial := by decide +kernel

theorem roundedRate :
    QKindsCarriesRounded 1 true (run 1) (run (3 / 2)) firstCounts (counts (3 / 2))
      first (precision (3 / 2)) initial (table (3 / 2) 0) := by decide +kernel

theorem roundedDiffers :
    ¬ QKindsCarries (run 1) (run (3 / 2)) firstCounts (counts (3 / 2))
      first (precision (3 / 2)) initial (table (3 / 2) 0) ∧
    first.zeta 0 * max first.floor (first.rate 0) = 1 ∧
    (table (3 / 2) 0).zeta 0 < first.zeta 0 := by decide +kernel

theorem mixedRefused : ¬ QPrecisionMode (some first) none ∧ ¬ QPrecisionMode none (some first) := by
  decide +kernel

theorem settingsRefused :
    ¬ QPrecisionFollows first { first with floor := 1 } initial initial ∧
    ¬ QPrecisionFollows first { first with omega := 1 / 2 } initial initial ∧
    ¬ QPrecisionFollows first { first with rate1 := fun _ => 1 } initial initial ∧
    ¬ QPrecisionFollows first first initial { initial with muted := fun _ => true } := by
  decide +kernel

theorem missingRefused : ¬ QInputStored initial none 0 ∧ ¬ QInputAt initial (.said 0) 0 := by
  decide +kernel

end QKindsCarryExample

end DarkTower.AIF
