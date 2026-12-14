import DarkTower.AIF.RationalCheckKinds

/-!
# Whole rational records with kinds

This module constructs whole records for the combined kinds checker.  The
first record has two kinds, two outcomes per kind, two states, one policy,
and two stored steps.  Kind zero is muted and receives nothing; kind one
receives a point.  Its prior precision is one half and its settled precision
is one.

The data were computed by
`holes/labs/wm-contract/lean-gen/kinds_run_records.py`.

A third, deliberately flat record passes at final tolerance `1/20`.  The
fourth record passes at the same tolerance with state-dependent likelihood
rows, a non-unit prior exponent, a point observation, a non-uniform posterior,
and a nonzero settled-rate update.  Changing either record's settled precision
by ten percent is refused at that tolerance.

Both records use `delta = 1/15`, logarithm tolerance `1/120`, 256 series
terms, and final tolerance `1/2`.  Kernel checking took about 3.5 seconds
for the point record and 4.3 seconds for the module after adding the spread
record.  The nine refusals brought a complete module check to 9.3 seconds.

The refusals change one item each.  An unrelated input kernel is refused by
the run belief clause and by `input`; a wrong `Az` is refused by `Flattens`
and `input`; the prior-tempered rate, omitted rate term, and wrong next rate
are refused by `precision`; learning for the absent kind is refused by
`learn_a`; its nonzero vector is refused by `vectors` and `input`; nonzero
precision on the muted kind is refused by `Flattens.precision`; and the
all-points record with the wrong whole vector is refused by the run belief,
`input`, and counts clauses.

This example also exposed a checker implementation issue: a `Decidable`
instance assembled with `simp` on a goal can evaluate when compiled while
remaining stuck in kernel reduction, because the resulting decision value
is transported along a proposition equality.  The option clauses in
`RationalCheckKinds` now decide by matching directly on their data.  Thus a
producer must not treat agreement with `#eval` alone as kernel agreement.

Declared:
* the examples have two kinds, two outcomes per kind, two states, one policy,
  and two stored steps;
* ordinary floating-point run output is not expected to be directly
  kernel-checkable: `LogCert` becomes costly for larger denominators;
* no three-level or stacked kinds record is constructed here.
-/

namespace DarkTower.AIF.QKindsRunExample

abbrev nOk : Fin 2 → ℕ := fun _ => 2
abbrev nO : ℕ := ∏ _ : Fin 2, 2
abbrev v2 (a b : ℚ) : Fin 2 → ℚ := fun i => if i = 0 then a else b

abbrev δ : ℚ := 1 / 15
abbrev δl : ℚ := 1 / 120
abbrev B : ℚ := 1
abbrev terms : ℕ := 256
abbrev ε : ℚ := 1 / 2

abbrev table : QKindTables 2 nOk 2 nO where
  nΩ := ∑ _ : Fin 2, 2
  tagged := finSigmaFinEquiv.symm
  Ak := fun _ _ a => if a = 0 then 1 / 4 else 3 / 4
  zeta := fun m => if m = 0 then 0 else 1 / 2
  rate0 := fun m => if m = 0 then 1 else 2
  muted := fun m => m = 0
  rcvK := fun m => m ≠ 0
  vecK := fun m => if m = 0 then v2 0 0 else v2 0 1
  Az := fun m _ a => if m = 0 then 1 / 2 else if a = 0 then 365 / 1000 else 635 / 1000
  Ck := fun _ _ => 1 / 2
  obsK := fun _ => 1
  whole := finPiFinEquiv.symm

abbrev flattenCert : QTemperCert 2 nOk 2 where
  logA := fun _ _ a => if a = 0 then -13862 / 10000 else -2877 / 10000
  w := fun m _ a => if m = 0 then 1 else if a = 0 then 1 / 2 else 866 / 1000

abbrev precisionCert : QPrecisionCert 2 nOk 2 where
  temper := {
    logA := flattenCert.logA
    w := fun m _ a => if m = 0 then 1 else if a = 0 then 1 / 4 else 3 / 4 }
  Tz := fun m _ a => if m = 0 then 1 / 2 else if a = 0 then 1 / 4 else 3 / 4

abbrev kernel (s : Fin 2) (i : Fin 4) : ℚ :=
  table.Az (table.tagged i).1 s (table.tagged i).2

abbrev logKernel (_ : Fin 2) (i : Fin 4) : ℚ :=
  if (table.tagged i).1 = 0 then -6931 / 10000
  else if (table.tagged i).2 = 0 then -1008 / 1000 else -4541 / 10000

abbrev xi (i : Fin 4) : ℚ := table.vecK (table.tagged i).1 (table.tagged i).2
abbrev wholeA (o : Fin nO) : ℚ := ∏ m, table.Az m 0 (table.whole o m)

abbrev logs : QRollout 1 2 nO 1 where
  logA := fun _ o => if table.whole o 1 = 0 then -1701 / 1000 else -11473 / 10000
  logC := fun _ _ => -13862 / 10000
  logPred := fun _ _ o => if table.whole o 1 = 0 then -1701 / 1000 else -11473 / 10000

abbrev receipt : QRcv 2 nO :=
  .soft 4 kernel logKernel xi (fun _ => 635 / 1000) (fun _ => 0)

abbrev step (t : Fin 2) : QStepRecord 1 2 nO 1 1 where
  step := t
  A := fun _ o => wholeA o
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 4
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := table.whole.symm (fun _ => 1)
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some (if t = 0 then 0 else 4541 / 10000)
  logEvidence := fun _ => some (-4541 / 10000)
  belief := fun _ => some (v2 (1 / 2) (1 / 2))
  F := fun _ => ⟨some (if t = 0 then 4541 / 10000 else 9083 / 10000), .computed⟩
  risk := fun _ => ⟨if t = 0 then 369 / 10000 else 0, .computed⟩
  ambiguity := fun _ => ⟨if t = 0 then 6747 / 5000 else 0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => if t = 0 then 13863 / 10000 else 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (1 / 2) (1 / 2)
  action := if t = 0 then some 0 else none
  handedDown := if t = 0 then some (fun _ => 1 / 4) else none
  handedFirst := if t = 0 then some (fun _ => 1 / 4) else none

abbrev record : QTrialRecord 1 2 nO 1 1 where
  stop := 1
  step := fun t => some (step t)
  rcv := fun _ => some receipt
  logs := fun _ => logs
  smoothed := fun _ => some (v2 (1 / 2) (1 / 2))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun t => some (if t = 0 then 1 else 0)
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => 1
  dAfter := fun _ => 3 / 2
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

abbrev tables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some table

abbrev counts : QKindCountTables 2 nOk 2 where
  aBefore := fun _ _ a => if a = 0 then 1 else 3
  aAfter := fun m _ a => if m = 0 then (if a = 0 then 1 else 3)
    else if a = 0 then 1 else 4
  cBefore := fun _ _ => 1
  cAfter := fun m a => if m = 0 then 1 else if a = 0 then 1 else 3

abbrev precision : QTrialPrecision 2 where
  zeta := fun m => if m = 0 then 0 else 1
  rate := fun m => if m = 0 then 1 else 5803 / 4000
  floor := 1 / 4
  rate1 := table.rate0
  omega := 1
  next := fun m => if m = 0 then 1 else 5803 / 4000

abbrev certs : QTrialKindsCert 2 nOk 2 1 where
  flatten := fun _ => flattenCert
  precision := precisionCert

/-- The complete two-step record passes the combined checker. -/
theorem check_record :
    checkKinds record table tables precision counts certs δ δl B terms ε = true := by
  decide +kernel

/-- Therefore its real reading has the bundled kinds validity relation. -/
theorem record_valid :
    record.toReal.KindsValid table.toReal
      (fun t => (tables t).map QKindTables.toReal) precision.toReal counts.toReal (ε : ℝ) :=
  checkKinds_sound check_record

/-! ## A spread-out received vector -/

abbrev spreadTable : QKindTables 2 nOk 2 nO :=
  { table with vecK := fun m => if m = 0 then v2 0 0 else v2 (1 / 2) (1 / 2) }

abbrev spreadXi (i : Fin 4) : ℚ :=
  spreadTable.vecK (spreadTable.tagged i).1 (spreadTable.tagged i).2

abbrev spreadReceipt : QRcv 2 nO :=
  .soft 4 kernel logKernel spreadXi (fun _ => 481 / 1000) (fun _ => 0)

abbrev spreadStep (t : Fin 2) : QStepRecord 1 2 nO 1 1 :=
  { step t with
    FBefore := fun _ => some (if t = 0 then 0 else 731 / 1000)
    logEvidence := fun _ => some (if t = 0 then -731 / 1000 else -4541 / 10000)
    F := fun _ => ⟨some (if t = 0 then 731 / 1000 else 11851 / 10000), .computed⟩ }

abbrev spreadRecord : QTrialRecord 1 2 nO 1 1 :=
  { record with
    step := fun t => some (spreadStep t)
    rcv := fun t => some (if t = 0 then spreadReceipt else receipt) }

abbrev spreadTables : Fin 2 → Option (QKindTables 2 nOk 2 nO) :=
  fun t => some (if t = 0 then spreadTable else table)

abbrev spreadCounts : QKindCountTables 2 nOk 2 where
  aBefore := counts.aBefore
  aAfter := fun m _ a => if m = 0 then (if a = 0 then 1 else 3)
    else if a = 0 then 5 / 4 else 15 / 4
  cBefore := counts.cBefore
  cAfter := fun m a => if m = 0 then 1 else if a = 0 then 3 / 2 else 5 / 2

abbrev spreadPrecisionCert : QPrecisionCert 2 nOk 2 where
  temper := flattenCert
  Tz := table.Az

abbrev spreadPrecision : QTrialPrecision 2 where
  zeta := fun m => if m = 0 then 0 else 1 / 2
  rate := fun m => if m = 0 then 1 else 349469 / 200000
  floor := 1 / 4
  rate1 := table.rate0
  omega := 1
  next := fun m => if m = 0 then 1 else 349469 / 200000

abbrev spreadCerts : QTrialKindsCert 2 nOk 2 1 where
  flatten := fun _ => flattenCert
  precision := spreadPrecisionCert

/-- A non-point received vector also passes the whole checker. -/
theorem check_spreadRecord :
    checkKinds spreadRecord table spreadTables spreadPrecision spreadCounts
      spreadCerts δ δl B terms ε = true := by
  decide +kernel

theorem spreadRecord_valid :
    spreadRecord.toReal.KindsValid table.toReal
      (fun t => (spreadTables t).map QKindTables.toReal) spreadPrecision.toReal
      spreadCounts.toReal (ε : ℝ) :=
  checkKinds_sound check_spreadRecord

/-! ## A record checked at tolerance one twentieth -/

namespace Tight

abbrev δ : ℚ := 1 / 200
abbrev δl : ℚ := 1 / 2000
abbrev terms : ℕ := 4096
abbrev ε : ℚ := 1 / 20

abbrev table : QKindTables 2 nOk 2 nO where
  nΩ := ∑ _ : Fin 2, 2
  tagged := finSigmaFinEquiv.symm
  Ak := fun _ _ _ => 1 / 2
  zeta := fun m => if m = 0 then 0 else 1
  rate0 := fun _ => 1
  muted := fun m => m = 0
  rcvK := fun m => m ≠ 0
  vecK := fun m => if m = 0 then v2 0 0 else v2 (1 / 2) (1 / 2)
  Az := fun _ _ _ => 1 / 2
  Ck := fun _ _ => 1 / 2
  obsK := fun _ => 1
  whole := finPiFinEquiv.symm

abbrev flattenCert : QTemperCert 2 nOk 2 where
  logA := fun _ _ _ => -6931 / 10000
  w := fun m _ _ => if m = 0 then 1 else 1 / 2

abbrev precisionCert : QPrecisionCert 2 nOk 2 where
  temper := {
    logA := flattenCert.logA
    w := fun m _ _ => if m = 0 then 1 else 1 / 2 }
  Tz := fun _ _ _ => 1 / 2

abbrev kernel (_ : Fin 2) (_ : Fin 4) : ℚ := 1 / 2
abbrev logKernel (_ : Fin 2) (_ : Fin 4) : ℚ := -6931 / 10000
abbrev xi (i : Fin 4) : ℚ := table.vecK (table.tagged i).1 (table.tagged i).2

abbrev logs : QRollout 1 2 nO 1 where
  logA := fun _ _ => -13862 / 10000
  logC := fun _ _ => -13862 / 10000
  logPred := fun _ _ _ => -13862 / 10000

abbrev receipt : QRcv 2 nO :=
  .soft 4 kernel logKernel xi (fun _ => 1 / 2) (fun _ => 0)

abbrev step (t : Fin 2) : QStepRecord 1 2 nO 1 1 where
  step := t
  A := fun _ _ => 1 / 4
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 4
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := table.whole.symm (fun _ => 1)
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some (if t = 0 then 0 else 6931 / 10000)
  logEvidence := fun _ => some (-6931 / 10000)
  belief := fun _ => some (v2 (1 / 2) (1 / 2))
  F := fun _ => ⟨some (if t = 0 then 6931 / 10000 else 6931 / 5000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨if t = 0 then 6931 / 5000 else 0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => if t = 0 then 6931 / 5000 else 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (1 / 2) (1 / 2)
  action := if t = 0 then some 0 else none
  handedDown := if t = 0 then some (fun _ => 1 / 4) else none
  handedFirst := if t = 0 then some (fun _ => 1 / 4) else none

abbrev record : QTrialRecord 1 2 nO 1 1 where
  stop := 1
  step := fun t => some (step t)
  rcv := fun _ => some receipt
  logs := fun _ => logs
  smoothed := fun _ => some (v2 (1 / 2) (1 / 2))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun t => some (if t = 0 then 1 else 0)
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => 1
  dAfter := fun _ => 3 / 2
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

abbrev tables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some table

abbrev counts : QKindCountTables 2 nOk 2 where
  aBefore := fun _ _ _ => 1
  aAfter := fun m _ _ => if m = 0 then 1 else 3 / 2
  cBefore := fun _ _ => 1
  cAfter := fun m _ => if m = 0 then 1 else 2

abbrev precision : QTrialPrecision 2 where
  zeta := fun m => if m = 0 then 0 else 1
  rate := fun _ => 1
  floor := 1 / 4
  rate1 := table.rate0
  omega := 1
  next := fun _ => 1

abbrev certs : QTrialKindsCert 2 nOk 2 1 where
  flatten := fun _ => flattenCert
  precision := precisionCert

/-- The complete record passes with final tolerance one twentieth. -/
theorem check_record :
    checkKinds record table tables precision counts certs δ δl B terms ε = true := by
  decide +kernel

/-- The tight rational check certifies the bundled real relation. -/
theorem record_valid :
    record.toReal.KindsValid table.toReal
      (fun t => (tables t).map QKindTables.toReal) precision.toReal counts.toReal (ε : ℝ) :=
  checkKinds_sound check_record

abbrev wrongSettled : QTrialPrecision 2 :=
  { precision with zeta := fun m => if m = 0 then 0 else 11 / 10 }

abbrev wrongSettledB : ℚ := 11 / 10

abbrev wrongSettledPrecisionCert : QPrecisionCert 2 nOk 2 where
  temper := {
    logA := flattenCert.logA
    w := fun m _ _ => if m = 0 then 1 else 46652 / 100000 }
  Tz := precisionCert.Tz

abbrev wrongSettledCerts : QTrialKindsCert 2 nOk 2 1 where
  flatten := certs.flatten
  precision := wrongSettledPrecisionCert

/-- A ten-percent error in settled precision is refused at the same tolerance. -/
theorem check_wrongSettled :
    checkKinds record table tables wrongSettled counts wrongSettledCerts
      δ δl wrongSettledB terms ε = false := by
  decide +kernel

end Tight

/-! ## An informative record checked at tolerance one twentieth -/

namespace TightInformative

abbrev δ : ℚ := 1 / 200
abbrev δl : ℚ := 1 / 2000
abbrev B : ℚ := 1
abbrev terms : ℕ := 16384
abbrev ε : ℚ := 1 / 20

abbrev table : QKindTables 2 nOk 2 nO where
  nΩ := ∑ _ : Fin 2, 2
  tagged := finSigmaFinEquiv.symm
  Ak := fun m s a => if m = 0 then 1 / 2
    else if s = a then 1 / 4 else 3 / 4
  zeta := fun m => if m = 0 then 0 else 10000 / 11367
  rate0 := fun m => if m = 0 then 1 else 11367 / 10000
  muted := fun m => m = 0
  rcvK := fun m => m ≠ 0
  vecK := fun m => if m = 0 then v2 0 0 else v2 0 1
  Az := fun m s a => if m = 0 then 1 / 2
    else if s = a then 27558 / 100000 else 72442 / 100000
  Ck := fun _ _ => 1 / 2
  obsK := fun _ => 1
  whole := finPiFinEquiv.symm

abbrev flattenCert : QTemperCert 2 nOk 2 where
  logA := fun m s a => if m = 0 then -69315 / 100000
    else if s = a then -138629 / 100000 else -28768 / 100000
  w := fun m s a => if m = 0 then 1
    else if s = a then 29535 / 100000 else 77640 / 100000

abbrev precisionCert : QPrecisionCert 2 nOk 2 where
  temper := {
    logA := flattenCert.logA
    w := fun m s a => if m = 0 then 1
      else if s = a then 1 / 4 else 3 / 4 }
  Tz := fun m s a => if m = 0 then 1 / 2
    else if s = a then 1 / 4 else 3 / 4

abbrev kernel (s : Fin 2) (i : Fin 4) : ℚ :=
  table.Az (table.tagged i).1 s (table.tagged i).2

abbrev logKernel (s : Fin 2) (i : Fin 4) : ℚ :=
  if (table.tagged i).1 = 0 then -69315 / 100000
  else if s = (table.tagged i).2 then -128888 / 100000 else -32238 / 100000

abbrev xi (i : Fin 4) : ℚ := table.vecK (table.tagged i).1 (table.tagged i).2

abbrev logs : QRollout 1 2 nO 1 where
  logA := fun s o => if s = table.whole o 1 then -198202 / 100000 else -101553 / 100000
  logC := fun _ _ => -138629 / 100000
  logPred := fun _ _ _ => -138629 / 100000

abbrev receipt : QRcv 2 nO :=
  .soft 4 kernel logKernel xi
    (fun s => if s = 0 then 72442 / 100000 else 27558 / 100000) (fun _ => 0)

abbrev step (t : Fin 2) : QStepRecord 1 2 nO 1 1 where
  step := t
  A := fun s o => if s = table.whole o 1 then 13779 / 100000 else 36221 / 100000
  B := fun _ _ _ => 1 / 2
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 4
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := table.whole.symm (fun _ => 1)
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some (if t = 0 then 0 else 69315 / 100000)
  logEvidence := fun _ => some (-69315 / 100000)
  belief := fun _ => some (v2 (72442 / 100000) (27558 / 100000))
  F := fun _ => ⟨some (if t = 0 then 69315 / 100000 else 138629 / 100000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨if t = 0 then 128188 / 100000 else 0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => if t = 0 then 128188 / 100000 else 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (72442 / 100000) (27558 / 100000)
  action := if t = 0 then some 0 else none
  handedDown := if t = 0 then some (fun _ => 1 / 4) else none
  handedFirst := if t = 0 then some (fun _ => 1 / 4) else none

abbrev record : QTrialRecord 1 2 nO 1 1 where
  stop := 1
  step := fun t => some (step t)
  rcv := fun _ => some receipt
  logs := fun _ => logs
  smoothed := fun t => some (if t = 0 then v2 (9 / 10) (1 / 10)
    else v2 (72442 / 100000) (27558 / 100000))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun t => some (if t = 0 then 1 else 0)
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => 1
  dAfter := v2 (19 / 10) (11 / 10)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

abbrev tables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some table

abbrev counts : QKindCountTables 2 nOk 2 where
  aBefore := fun m s a => if m = 0 then 1
    else if s = a then 1 else 3
  aAfter := fun m s a => if m = 0 then 1
    else if a = 0 then (if s = 0 then 1 else 3)
    else if s = 0 then 231221 / 50000 else 68779 / 50000
  cBefore := fun _ _ => 1
  cAfter := fun m a => if m = 0 then 1 else if a = 0 then 1 else 3

abbrev precision : QTrialPrecision 2 where
  zeta := fun m => if m = 0 then 0 else 1
  rate := fun _ => 1
  floor := 1 / 4
  rate1 := table.rate0
  omega := 1
  next := fun _ => 1

abbrev certs : QTrialKindsCert 2 nOk 2 1 where
  flatten := fun _ => flattenCert
  precision := precisionCert

/-- The informative complete record passes at tolerance one twentieth. -/
theorem check_record :
    checkKinds record table tables precision counts certs δ δl B terms ε = true := by
  decide +kernel

/-- The informative rational record certifies the bundled real relation. -/
theorem record_valid :
    record.toReal.KindsValid table.toReal
      (fun t => (tables t).map QKindTables.toReal) precision.toReal counts.toReal (ε : ℝ) :=
  checkKinds_sound check_record

abbrev wrongSettled : QTrialPrecision 2 :=
  { precision with
    zeta := fun m => if m = 0 then 0 else 11 / 10
    rate := fun m => if m = 0 then 1 else 2610053151 / 2500000000
    next := fun m => if m = 0 then 1 else 2610053151 / 2500000000 }

abbrev wrongSettledB : ℚ := 11 / 10

abbrev wrongSettledPrecisionCert : QPrecisionCert 2 nOk 2 where
  temper := {
    logA := flattenCert.logA
    w := fun m s a => if m = 0 then 1
      else if s = a then 21764 / 100000 else 72873 / 100000 }
  Tz := fun m s a => if m = 0 then 1 / 2
    else if s = a then 22997 / 100000 else 77003 / 100000

abbrev wrongSettledCerts : QTrialKindsCert 2 nOk 2 1 where
  flatten := certs.flatten
  precision := wrongSettledPrecisionCert

/-- A ten-percent settled-precision error is refused at the same tolerance. -/
theorem check_wrongSettled :
    checkKinds record table tables wrongSettled counts wrongSettledCerts
      δ δl wrongSettledB terms ε = false := by
  decide +kernel

end TightInformative

/-! ## Whole-record refusals -/

abbrev wrongKernelReceipt : QRcv 2 nO :=
  .soft 4 (fun _ _ => 1 / 2) (fun _ _ => -6931 / 10000) xi
    (fun _ => 635 / 1000) (fun _ => 0)
abbrev wrongKernelRecord : QTrialRecord 1 2 nO 1 1 :=
  { record with rcv := fun _ => some wrongKernelReceipt }

abbrev wrongAzTable : QKindTables 2 nOk 2 nO :=
  { table with Az := fun m _ a => if m = 0 then 1 / 2 else if a = 0 then 1 / 4 else 3 / 4 }
abbrev wrongAzTables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some wrongAzTable

abbrev wrongPriorPrecision : QTrialPrecision 2 :=
  { precision with rate := fun m => if m = 0 then 1 else 239619 / 200000 }
abbrev wrongOmittedPrecision : QTrialPrecision 2 :=
  { precision with rate := table.rate0 }
abbrev wrongNextPrecision : QTrialPrecision 2 :=
  { precision with next := fun _ => 0 }

abbrev wrongNothingCounts : QKindCountTables 2 nOk 2 :=
  { counts with aAfter := fun m s a =>
      if m = 0 ∧ a = 0 then 2 else counts.aAfter m s a }

abbrev wrongVecTable : QKindTables 2 nOk 2 nO :=
  { table with vecK := fun m => if m = 0 then v2 1 0 else v2 0 1 }
abbrev wrongVecTables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some wrongVecTable

abbrev wrongMutedTable : QKindTables 2 nOk 2 nO :=
  { table with zeta := fun m => if m = 0 then 1 else 1 / 2 }
abbrev wrongMutedTables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some wrongMutedTable

abbrev allPointsTable : QKindTables 2 nOk 2 nO :=
  { table with
    rcvK := fun _ => true
    vecK := fun _ => v2 0 1 }
abbrev allPointsTables : Fin 2 → Option (QKindTables 2 nOk 2 nO) := fun _ => some allPointsTable
abbrev allPointsXi (i : Fin 4) : ℚ :=
  allPointsTable.vecK (allPointsTable.tagged i).1 (allPointsTable.tagged i).2
abbrev wrongOutcomeReceipt : QRcv 2 nO :=
  .soft 4 kernel logKernel allPointsXi (fun _ => 635 / 1000) (fun _ => 0)
abbrev wrongOutcomeRecord : QTrialRecord 1 2 nO 1 1 :=
  { record with rcv := fun _ => some wrongOutcomeReceipt }

theorem refuse_wrongKernel :
    checkKinds wrongKernelRecord table tables precision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_wrongAz :
    checkKinds record wrongAzTable wrongAzTables precision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_wrongPriorRate :
    checkKinds record table tables wrongPriorPrecision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_omittedRate :
    checkKinds record table tables wrongOmittedPrecision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_wrongNext :
    checkKinds record table tables wrongNextPrecision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_learningNothing :
    checkKinds record table tables precision wrongNothingCounts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_nonzeroUnreceived :
    checkKinds record wrongVecTable wrongVecTables precision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_mutedPrecision :
    checkKinds record wrongMutedTable wrongMutedTables precision counts certs δ δl B terms ε = false := by
  decide +kernel

theorem refuse_wrongWholeOutcome :
    checkKinds wrongOutcomeRecord allPointsTable allPointsTables precision counts certs
      δ δl B terms ε = false := by
  decide +kernel

end DarkTower.AIF.QKindsRunExample
