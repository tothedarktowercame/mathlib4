import DarkTower.AIF.RationalCheckTrial

/-! # Clojure/Lean agreement fixture for the generic run checker

This module encodes the serialized TEST FIXTURE
`a0-run-record-switching.edn` (sha256
`4cd61177ba706699dbfa4de957167e77da31e37f1c56f2af8783a6e557f8364a`).
It is not live data.

The serialized learning fields say `learning-not-implemented`. The generated
records therefore use erased placeholders only to inhabit `QTrialRecord`;
`checkRun_replaceErased` proves that every such choice is irrelevant to
`checkRun`. No placeholder is asserted to be retained record data. The habit
status has the same representational issue and is likewise erased; `checkRun`
reads its value, not that status.

The full count-derived TEST FIXTURE `a0-full-record-counts-v3.edn`
(sha256 `9e1f65a82c15e7abc34575f1dc51744221de77797a5780ae4a6b687600a69568`)
is also not live data. Its learning fields and `.computed` habit statuses are
retained values, so its `check` and `QCountsValid` theorems use no erased
learning placeholders.
-/

namespace DarkTower.WarMachine.GenericRunCheck

open DarkTower.AIF

set_option maxHeartbeats 800000
set_option maxRecDepth 100000

def erasedStatus : QuantityStatus := .declaredNeutral

/-- Replace every learning/count field absent from the serialized fixture. -/
def replaceErased {nP nS nO nU H : ℕ} (R : QTrialRecord nP nS nO nU H)
    (etaA etaC etaE omegaA omegaC omegaD omegaE : ℚ)
    (wholeCounts : Option (QWholeCounts nS nO))
    (dBefore dAfter : Fin nS → ℚ) (eBefore eAfter : Fin nP → ℚ) :
    QTrialRecord nP nS nO nU H :=
  { stop := R.stop, step := R.step, rcv := R.rcv, logs := R.logs,
    smoothed := R.smoothed,
    etaA := etaA, etaC := etaC, etaE := etaE,
    omegaA := omegaA, omegaC := omegaC, omegaD := omegaD, omegaE := omegaE,
    testValue := R.testValue, testBound := R.testBound,
    wholeCounts := wholeCounts, dBefore := dBefore, dAfter := dAfter,
    eBefore := eBefore, eAfter := eAfter, dHanded := R.dHanded }

/-- The run-only checker does not inspect any absent learning/count field. -/
theorem checkRun_replaceErased {nP nS nO nU H : ℕ}
    (R : QTrialRecord nP nS nO nU H)
    (etaA etaC etaE omegaA omegaC omegaD omegaE : ℚ)
    (wholeCounts : Option (QWholeCounts nS nO))
    (dBefore dAfter : Fin nS → ℚ) (eBefore eAfter : Fin nP → ℚ)
    (δ δl : ℚ) (n : ℕ) :
    (replaceErased R etaA etaC etaE omegaA omegaC omegaD omegaE
      wholeCounts dBefore dAfter eBefore eAfter).checkRun δ δl n =
      R.checkRun δ δl n := rfl

-- BEGIN GENERATED GENERIC RUN CHECK
def recordAtDelta : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    F := ![{ value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }]
    risk := ![{ value := 311214739 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }, { value := 4086017813 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 8589934592, 14379348055 / 8589934592, 21928954203 / 8589934592, 14379348055 / 8589934592]
    logPosterior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    posterior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    logPrior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    policyPrior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    beta := 2125697 / 2097152
    stateEstimate := ![1, 0]
    action := some (0)
    handedDown := some (![229837101611 / 346499507710, 116662406099 / 346499507710])
    handedFirst := some (![9 / 10, 1 / 10]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    FBefore := ![some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736)]
    logEvidence := ![some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    F := ![{ value := some (165472762033 / 68719476736), status := .computed }, { value := some (165472762033 / 68719476736), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }]
    risk := ![{ value := 311214739 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 311214739 / 4294967296, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 17179869184, 21928954203 / 17179869184, 21928954203 / 17179869184, 6829741907 / 17179869184]
    logPosterior := ![some (-44531387 / 16777216), some (-59026967 / 16777216), some (-11081827 / 8388608), some (-1917019 / 4194304)]
    posterior := ![17179869260 / 244206894041, 7240819789 / 244206894041, 65167382944 / 244206894041, 154618822048 / 244206894041]
    logPrior := ![some (-17529499 / 16777216), some (-32025079 / 16777216), some (-32025079 / 16777216), some (-17529499 / 16777216)]
    policyPrior := ![4294967301 / 12210344485, 3620409883 / 24420688970, 3620409883 / 24420688970, 4294967301 / 12210344485]
    beta := 17066273 / 16777216
    stateEstimate := ![24420689049 / 244206894041, 219786204992 / 244206894041]
    action := some (1)
    handedDown := some (![323719284901 / 488413788082, 164694503181 / 488413788082])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    FBefore := ![some (165472762033 / 68719476736), some (165472762033 / 68719476736), some (7240319505 / 34359738368), some (7240319505 / 34359738368)]
    logEvidence := ![some (-1767657 / 16777216), some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    F := ![{ value := some (86356540769 / 34359738368), status := .computed }, { value := some (323705204561 / 68719476736), status := .computed }, { value := some (86356540769 / 34359738368), status := .computed }, { value := some (21720958515 / 68719476736), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-77261935 / 16777216), some (-1262457 / 524288), some (-3535313 / 16777216)]
    posterior := ![34359738488 / 381774869453, 3817748701 / 381774869453, 34359738488 / 381774869453, 309237643776 / 381774869453]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![343597382264 / 381774869453, 38177487189 / 381774869453]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![1, 0]), some (![38177487189 / 381774869453, 343597382264 / 381774869453]), some (![343597382264 / 381774869453, 38177487189 / 381774869453])]
  etaA := 0, etaC := 0, etaE := 0
  omegaA := 0, omegaC := 0, omegaD := 0, omegaE := 0
  testValue := ![some (0), some (24420689049 / 244206894041), some (38177487189 / 381774869453)]
  testBound := -1
  wholeCounts := none
  dBefore := ![0, 0], dAfter := ![0, 0]
  eBefore := ![0, 0, 0, 0], eAfter := ![0, 0, 0, 0]
  dHanded := none }

def recordAtSmallerDelta : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    F := ![{ value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }]
    risk := ![{ value := 311214739 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }, { value := 4086017813 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 8589934592, 14379348055 / 8589934592, 21928954203 / 8589934592, 14379348055 / 8589934592]
    logPosterior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    posterior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    logPrior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    policyPrior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    beta := 2125697 / 2097152
    stateEstimate := ![1, 0]
    action := some (0)
    handedDown := some (![229837101611 / 346499507710, 116662406099 / 346499507710])
    handedFirst := some (![9 / 10, 1 / 10]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    FBefore := ![some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736)]
    logEvidence := ![some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    F := ![{ value := some (165472762033 / 68719476736), status := .computed }, { value := some (165472762033 / 68719476736), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }]
    risk := ![{ value := 311214739 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 311214739 / 4294967296, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 17179869184, 21928954203 / 17179869184, 21928954203 / 17179869184, 6829741907 / 17179869184]
    logPosterior := ![some (-44531387 / 16777216), some (-59026967 / 16777216), some (-11081827 / 8388608), some (-1917019 / 4194304)]
    posterior := ![17179869260 / 244206894041, 7240819789 / 244206894041, 65167382944 / 244206894041, 154618822048 / 244206894041]
    logPrior := ![some (-17529499 / 16777216), some (-32025079 / 16777216), some (-32025079 / 16777216), some (-17529499 / 16777216)]
    policyPrior := ![4294967301 / 12210344485, 3620409883 / 24420688970, 3620409883 / 24420688970, 4294967301 / 12210344485]
    beta := 17066273 / 16777216
    stateEstimate := ![24420689049 / 244206894041, 219786204992 / 244206894041]
    action := some (1)
    handedDown := some (![323719284901 / 488413788082, 164694503181 / 488413788082])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    FBefore := ![some (165472762033 / 68719476736), some (165472762033 / 68719476736), some (7240319505 / 34359738368), some (7240319505 / 34359738368)]
    logEvidence := ![some (-1767657 / 16777216), some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    F := ![{ value := some (86356540769 / 34359738368), status := .computed }, { value := some (323705204561 / 68719476736), status := .computed }, { value := some (86356540769 / 34359738368), status := .computed }, { value := some (21720958515 / 68719476736), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-77261935 / 16777216), some (-1262457 / 524288), some (-3535313 / 16777216)]
    posterior := ![34359738488 / 381774869453, 3817748701 / 381774869453, 34359738488 / 381774869453, 309237643776 / 381774869453]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![343597382264 / 381774869453, 38177487189 / 381774869453]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![1, 0]), some (![38177487189 / 381774869453, 343597382264 / 381774869453]), some (![343597382264 / 381774869453, 38177487189 / 381774869453])]
  etaA := 0, etaC := 0, etaE := 0
  omegaA := 0, omegaC := 0, omegaD := 0, omegaE := 0
  testValue := ![some (0), some (24420689049 / 244206894041), some (38177487189 / 381774869453)]
  testBound := -1
  wholeCounts := none
  dBefore := ![0, 0], dAfter := ![0, 0]
  eBefore := ![0, 0, 0, 0], eAfter := ![0, 0, 0, 0]
  dHanded := none }

def recordPosteriorStep2Changed : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    F := ![{ value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }]
    risk := ![{ value := 311214739 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }, { value := 4086017813 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 8589934592, 14379348055 / 8589934592, 21928954203 / 8589934592, 14379348055 / 8589934592]
    logPosterior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    posterior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    logPrior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    policyPrior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    beta := 2125697 / 2097152
    stateEstimate := ![1, 0]
    action := some (0)
    handedDown := some (![229837101611 / 346499507710, 116662406099 / 346499507710])
    handedFirst := some (![9 / 10, 1 / 10]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    FBefore := ![some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736)]
    logEvidence := ![some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    F := ![{ value := some (165472762033 / 68719476736), status := .computed }, { value := some (165472762033 / 68719476736), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }]
    risk := ![{ value := 311214739 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 311214739 / 4294967296, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 17179869184, 21928954203 / 17179869184, 21928954203 / 17179869184, 6829741907 / 17179869184]
    logPosterior := ![some (-44531387 / 16777216), some (-59026967 / 16777216), some (-11081827 / 8388608), some (-1917019 / 4194304)]
    posterior := ![17179869260 / 244206894041, 7240819789 / 244206894041, 65167382944 / 244206894041, 154618822048 / 244206894041]
    logPrior := ![some (-17529499 / 16777216), some (-32025079 / 16777216), some (-32025079 / 16777216), some (-17529499 / 16777216)]
    policyPrior := ![4294967301 / 12210344485, 3620409883 / 24420688970, 3620409883 / 24420688970, 4294967301 / 12210344485]
    beta := 17066273 / 16777216
    stateEstimate := ![24420689049 / 244206894041, 219786204992 / 244206894041]
    action := some (1)
    handedDown := some (![323719284901 / 488413788082, 164694503181 / 488413788082])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    FBefore := ![some (165472762033 / 68719476736), some (165472762033 / 68719476736), some (7240319505 / 34359738368), some (7240319505 / 34359738368)]
    logEvidence := ![some (-1767657 / 16777216), some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    F := ![{ value := some (86356540769 / 34359738368), status := .computed }, { value := some (323705204561 / 68719476736), status := .computed }, { value := some (86356540769 / 34359738368), status := .computed }, { value := some (21720958515 / 68719476736), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-77261935 / 16777216), some (-1262457 / 524288), some (-3535313 / 16777216)]
    posterior := ![725372254333 / 3817748694530, 3817748701 / 381774869453, 34359738488 / 381774869453, 309237643776 / 381774869453]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![343597382264 / 381774869453, 38177487189 / 381774869453]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![1, 0]), some (![38177487189 / 381774869453, 343597382264 / 381774869453]), some (![343597382264 / 381774869453, 38177487189 / 381774869453])]
  etaA := 0, etaC := 0, etaE := 0
  omegaA := 0, omegaC := 0, omegaD := 0, omegaE := 0
  testValue := ![some (0), some (24420689049 / 244206894041), some (38177487189 / 381774869453)]
  testBound := -1
  wholeCounts := none
  dBefore := ![0, 0], dAfter := ![0, 0]
  eBefore := ![0, 0, 0, 0], eAfter := ![0, 0, 0, 0]
  dHanded := none }

def recordLogStep1Changed : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    F := ![{ value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }]
    risk := ![{ value := 311214739 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }, { value := 4086017813 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 8589934592, 14379348055 / 8589934592, 21928954203 / 8589934592, 14379348055 / 8589934592]
    logPosterior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    posterior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    logPrior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    policyPrior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    beta := 2125697 / 2097152
    stateEstimate := ![1, 0]
    action := some (0)
    handedDown := some (![229837101611 / 346499507710, 116662406099 / 346499507710])
    handedFirst := some (![9 / 10, 1 / 10]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    FBefore := ![some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736)]
    logEvidence := ![some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    F := ![{ value := some (165472762033 / 68719476736), status := .computed }, { value := some (165472762033 / 68719476736), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }]
    risk := ![{ value := 311214739 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 311214739 / 4294967296, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 17179869184, 21928954203 / 17179869184, 21928954203 / 17179869184, 6829741907 / 17179869184]
    logPosterior := ![some (-44531387 / 16777216), some (-59026967 / 16777216), some (-11081827 / 8388608), some (-1917019 / 4194304)]
    posterior := ![17179869260 / 244206894041, 7240819789 / 244206894041, 65167382944 / 244206894041, 154618822048 / 244206894041]
    logPrior := ![some (-17529499 / 16777216), some (-32025079 / 16777216), some (-32025079 / 16777216), some (-17529499 / 16777216)]
    policyPrior := ![4294967301 / 12210344485, 3620409883 / 24420688970, 3620409883 / 24420688970, 4294967301 / 12210344485]
    beta := 17066273 / 16777216
    stateEstimate := ![24420689049 / 244206894041, 219786204992 / 244206894041]
    action := some (1)
    handedDown := some (![323719284901 / 488413788082, 164694503181 / 488413788082])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    FBefore := ![some (165472762033 / 68719476736), some (165472762033 / 68719476736), some (7240319505 / 34359738368), some (7240319505 / 34359738368)]
    logEvidence := ![some (-1767657 / 16777216), some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    F := ![{ value := some (86356540769 / 34359738368), status := .computed }, { value := some (323705204561 / 68719476736), status := .computed }, { value := some (86356540769 / 34359738368), status := .computed }, { value := some (21720958515 / 68719476736), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-77261935 / 16777216), some (-1262457 / 524288), some (-3535313 / 16777216)]
    posterior := ![34359738488 / 381774869453, 3817748701 / 381774869453, 34359738488 / 381774869453, 309237643776 / 381774869453]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![343597382264 / 381774869453, 38177487189 / 381774869453]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![15009559 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![1, 0]), some (![38177487189 / 381774869453, 343597382264 / 381774869453]), some (![343597382264 / 381774869453, 38177487189 / 381774869453])]
  etaA := 0, etaC := 0, etaE := 0
  omegaA := 0, omegaC := 0, omegaD := 0, omegaE := 0
  testValue := ![some (0), some (24420689049 / 244206894041), some (38177487189 / 381774869453)]
  testBound := -1
  wholeCounts := none
  dBefore := ![0, 0], dAfter := ![0, 0]
  eBefore := ![0, 0, 0, 0], eAfter := ![0, 0, 0, 0]
  dHanded := none }

def recordEarlyTestAtBound : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![1, 0]), some (![1, 0])]
    F := ![{ value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }, { value := some (7240319505 / 68719476736), status := .computed }]
    risk := ![{ value := 311214739 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }, { value := 4086017813 / 2147483648, status := .computed }, { value := 549654069 / 536870912, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 8589934592, 14379348055 / 8589934592, 21928954203 / 8589934592, 14379348055 / 8589934592]
    logPosterior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    posterior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    logPrior := ![some (-11770191 / 16777216), some (-6579377 / 4194304), some (-20432413 / 8388608), some (-6579377 / 4194304)]
    policyPrior := ![17179869220 / 34649950771, 7218524635 / 34649950771, 3033032281 / 34649950771, 7218524635 / 34649950771]
    beta := 2125697 / 2097152
    stateEstimate := ![1, 0]
    action := some (0)
    handedDown := some (![229837101611 / 346499507710, 116662406099 / 346499507710])
    handedFirst := some (![9 / 10, 1 / 10]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    FBefore := ![some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736), some (7240319505 / 68719476736)]
    logEvidence := ![some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![1, 0]), some (![0, 1]), some (![0, 1])]
    F := ![{ value := some (165472762033 / 68719476736), status := .computed }, { value := some (165472762033 / 68719476736), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }, { value := some (7240319505 / 34359738368), status := .computed }]
    risk := ![{ value := 311214739 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 4086017813 / 4294967296, status := .computed }, { value := 311214739 / 4294967296, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![6829741907 / 17179869184, 21928954203 / 17179869184, 21928954203 / 17179869184, 6829741907 / 17179869184]
    logPosterior := ![some (-44531387 / 16777216), some (-59026967 / 16777216), some (-11081827 / 8388608), some (-1917019 / 4194304)]
    posterior := ![17179869260 / 244206894041, 7240819789 / 244206894041, 65167382944 / 244206894041, 154618822048 / 244206894041]
    logPrior := ![some (-17529499 / 16777216), some (-32025079 / 16777216), some (-32025079 / 16777216), some (-17529499 / 16777216)]
    policyPrior := ![4294967301 / 12210344485, 3620409883 / 24420688970, 3620409883 / 24420688970, 4294967301 / 12210344485]
    beta := 17066273 / 16777216
    stateEstimate := ![24420689049 / 244206894041, 219786204992 / 244206894041]
    action := some (1)
    handedDown := some (![323719284901 / 488413788082, 164694503181 / 488413788082])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1, 0]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }, { value := 1, status := erasedStatus }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    FBefore := ![some (165472762033 / 68719476736), some (165472762033 / 68719476736), some (7240319505 / 34359738368), some (7240319505 / 34359738368)]
    logEvidence := ![some (-1767657 / 16777216), some (-4828871 / 2097152), some (-4828871 / 2097152), some (-1767657 / 16777216)]
    belief := ![some (![1, 0]), some (![0, 1]), some (![0, 1]), some (![1, 0])]
    F := ![{ value := some (86356540769 / 34359738368), status := .computed }, { value := some (323705204561 / 68719476736), status := .computed }, { value := some (86356540769 / 34359738368), status := .computed }, { value := some (21720958515 / 68719476736), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-77261935 / 16777216), some (-1262457 / 524288), some (-3535313 / 16777216)]
    posterior := ![34359738488 / 381774869453, 3817748701 / 381774869453, 34359738488 / 381774869453, 309237643776 / 381774869453]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![343597382264 / 381774869453, 38177487189 / 381774869453]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![-4828871 / 2097152, -1767657 / 16777216], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-4828871 / 2097152, -1767657 / 16777216]], ![![0, 0], ![0, 0], ![-1767657 / 16777216, -4828871 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![1, 0]), some (![38177487189 / 381774869453, 343597382264 / 381774869453]), some (![343597382264 / 381774869453, 38177487189 / 381774869453])]
  etaA := 0, etaC := 0, etaE := 0
  omegaA := 0, omegaC := 0, omegaD := 0, omegaE := 0
  testValue := ![some (0), some (-1), some (38177487189 / 381774869453)]
  testBound := -1
  wholeCounts := none
  dBefore := ![0, 0], dAfter := ![0, 0]
  eBefore := ![0, 0, 0, 0], eAfter := ![0, 0, 0, 0]
  dHanded := none }

def record_at_delta_agrees_clojure : Bool := true

theorem record_at_delta_agrees : recordAtDelta.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = record_at_delta_agrees_clojure := by decide +kernel

def record_at_smaller_delta_agrees_clojure : Bool := false

theorem record_at_smaller_delta_agrees : recordAtSmallerDelta.checkRun (381817667198067867 / 2251799813685248000) (47200342077659 / 1125899906842624) 64 = record_at_smaller_delta_agrees_clojure := by decide +kernel

def posterior_step2_changed_agrees_clojure : Bool := false

theorem posterior_step2_changed_agrees : recordPosteriorStep2Changed.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = posterior_step2_changed_agrees_clojure := by decide +kernel

def log_step1_changed_agrees_clojure : Bool := false

theorem log_step1_changed_agrees : recordLogStep1Changed.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = log_step1_changed_agrees_clojure := by decide +kernel

def early_test_at_bound_agrees_clojure : Bool := false

theorem early_test_at_bound_agrees : recordEarlyTestAtBound.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = early_test_at_bound_agrees_clojure := by decide +kernel

/-! ## Full count-derived record

The smoothing-trust-boundary case is accepted because `QRunState` checks only
that the stored smoothed belief is a distribution; acceptance is not evidence
that it is the independently correct smoother. -/

def fullRecordAtDelta : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordCountsAtZero : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordSwappedEtaAAndEtaC : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 3, etaC := 1 / 2, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordChangedCAfter : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![61 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordSmoothingTrustBoundary : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![191367400087 / 1604633954894, 1413266554807 / 1604633954894]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 15398542594481 / 16046339548940], ![5806159512189 / 5806159509355, 137041683120449 / 16046339548940]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordStep1ObservationChanged : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordHandedDifferent : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := some (![1, 0]) }

def fullRecordHandedNotDistribution : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := some (![1 / 2, 1 / 4]) }

def fullRecordDeltaLZero : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def fullRecordDeltaLHalved : QTrialRecord 4 2 2 2 2 :=
{ stop := 2
  step := ![(some
  { step := 0
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2])]
    FBefore := ![some (0), some (0), some (0), some (0)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152), some (-1453635 / 2097152)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10])]
    F := ![{ value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }, { value := some (476327114767 / 687194767360), status := .computed }]
    risk := ![{ value := 3858955291 / 137438953472, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }, { value := 6160277271 / 4294967296, status := .computed }, { value := 200987827963 / 274877906944, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }, { value := 5584882951 / 8589934592, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![93217082507 / 137438953472, 379704082395 / 274877906944, 17905437493 / 8589934592, 379704082395 / 274877906944]
    logPosterior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    posterior := ![17179869260 / 38415138737, 8509954817 / 38415138737, 4215359843 / 38415138737, 8509954817 / 38415138737]
    logPrior := ![some (-6750425 / 8388608), some (-3160859 / 2097152), some (-18536447 / 8388608), some (-3160859 / 2097152)]
    policyPrior := ![4294967307 / 9603784667, 4254977401 / 19207569334, 1053839959 / 9603784667, 4254977401 / 19207569334]
    beta := 16791789 / 16777216
    stateEstimate := ![9 / 10, 1 / 10]
    action := some (0)
    handedDown := some (![1167810619097 / 1920756936850, 752946317753 / 1920756936850])
    handedFirst := some (![1 / 2, 1 / 2]) }), (some
  { step := 1
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 1
    priorUnder := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![1 / 10, 9 / 10])]
    FBefore := ![some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360), some (476327114767 / 687194767360)]
    logEvidence := ![some (-3596193 / 2097152), some (-3596193 / 2097152), some (-3329455 / 16777216), some (-3329455 / 16777216)]
    belief := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![1 / 82, 81 / 82])]
    F := ![{ value := some (1654727620127 / 687194767360), status := .computed }, { value := some (1654727620127 / 687194767360), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }, { value := some (200966112153561 / 225399883694080), status := .computed }]
    risk := ![{ value := 4942340371 / 34359738368, status := .computed }, { value := 4942340371 / 34359738368, status := .computed }, { value := 7900247593 / 8589934592, status := .computed }, { value := 2139112723 / 34359738368, status := .computed }]
    ambiguity := ![{ value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }, { value := 5584882951 / 17179869184, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![16112106273 / 34359738368, 16112106273 / 34359738368, 21385378137 / 17179869184, 13308878625 / 34359738368]
    logPosterior := ![some (-37071523 / 16777216), some (-37071523 / 16777216), some (-23898731 / 16777216), some (-1292687 / 2097152)]
    posterior := ![4294967333 / 39137413534, 4294967333 / 39137413534, 4708909494 / 19568706767, 10564829940 / 19568706767]
    logPrior := ![some (-10654483 / 8388608), some (-10654483 / 8388608), some (-4197033 / 2097152), some (-5004757 / 4194304)]
    policyPrior := ![17179869228 / 61181915723, 17179869228 / 61181915723, 8269304427 / 61181915723, 18552872840 / 61181915723]
    beta := 17802427 / 16777216
    stateEstimate := ![191367400087 / 1604633954894, 1413266554807 / 1604633954894]
    action := some (1)
    handedDown := some (![989706431719 / 1604633954894, 614927523175 / 1604633954894])
    handedFirst := none }), (some
  { step := 2
    A := ![![9 / 10, 1 / 10], ![1 / 10, 9 / 10]]
    B := ![![![1, 0], ![0, 1]], ![![0, 1], ![1, 0]]]
    D := ![1 / 2, 1 / 2]
    W := ![![0, 0], ![0, 0]]
    C := ![![3 / 4, 1 / 4], ![3 / 4, 1 / 4], ![3 / 4, 1 / 4]]
    E := ![{ value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }, { value := 1, status := .computed }]
    logE := ![0, 0, 0, 0]
    beta0 := 1
    policy := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]
    obs := 0
    priorUnder := ![some (![1 / 2, 1 / 2]), some (![1 / 2, 1 / 2]), some (![1 / 82, 81 / 82]), some (![81 / 82, 1 / 82])]
    FBefore := ![some (1654727620127 / 687194767360), some (1654727620127 / 687194767360), some (200966112153561 / 225399883694080), some (200966112153561 / 225399883694080)]
    logEvidence := ![some (-1453635 / 2097152), some (-1453635 / 2097152), some (-18534585 / 8388608), some (-487629 / 4194304)]
    belief := ![some (![9 / 10, 1 / 10]), some (![9 / 10, 1 / 10]), some (![1 / 10, 9 / 10]), some (![729 / 730, 1 / 730])]
    F := ![{ value := some (1065527367447 / 343597383680), status := .computed }, { value := some (1065527367447 / 343597383680), status := .computed }, { value := some (698985953086161 / 225399883694080), status := .computed }, { value := some (132667898415384499 / 131633532077342720), status := .computed }]
    risk := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    ambiguity := ![{ value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }, { value := 0, status := .computed }]
    novelty := ![{ value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }, { value := 0, status := .reducedIdenticallyZero "novelty matrix is zero" }]
    G := ![0, 0, 0, 0]
    logPosterior := ![some (-1262457 / 524288), some (-1262457 / 524288), some (-1262457 / 524288), some (-5279971 / 16777216)]
    posterior := ![4294967330 / 47721858981, 4294967330 / 47721858981, 4294967329 / 47721858981, 34836956992 / 47721858981]
    logPrior := ![some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576), some (-1453635 / 1048576)]
    policyPrior := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    beta := 1
    stateEstimate := ![6270652266761 / 6967391411226, 696739144465 / 6967391411226]
    action := none
    handedDown := none
    handedFirst := none })]
  rcv := ![some (.said 0), some (.said 1), some (.said 0)]
  logs := ![{ logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3329455 / 16777216, -3596193 / 2097152]], ![![0, 0], ![-3329455 / 16777216, -3596193 / 2097152], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3596193 / 2097152, -3329455 / 16777216]], ![![0, 0], ![-3596193 / 2097152, -3329455 / 16777216], ![-3329455 / 16777216, -3596193 / 2097152]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-1453635 / 2097152, -1453635 / 2097152]], ![![0, 0], ![0, 0], ![-18534585 / 8388608, -487629 / 4194304]], ![![0, 0], ![0, 0], ![-487629 / 4194304, -18534585 / 8388608]]] }, { logA := ![![-1767657 / 16777216, -4828871 / 2097152], ![-4828871 / 2097152, -1767657 / 16777216]], logC := ![![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576], ![-4826505 / 16777216, -1453635 / 1048576]], logPred := ![![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]], ![![0, 0], ![0, 0], ![0, 0]]] }]
  smoothed := ![some (![31353261333221 / 34836957056130, 3483695722909 / 34836957056130]), some (![3483695722909 / 34836957056130, 31353261333221 / 34836957056130]), some (![6270652266761 / 6967391411226, 696739144465 / 6967391411226])]
  etaA := 1 / 2, etaC := 1 / 3, etaE := 1 / 4
  omegaA := 9 / 10, omegaC := 4 / 5, omegaD := 3 / 4, omegaE := 2 / 3
  testValue := ![some (1 / 10), some (191367400087 / 1604633954894), some (696739144465 / 6967391411226)]
  testBound := -1
  wholeCounts := some { aBefore := ![![9, 1], ![1, 9]], aAfter := ![![52255435581361 / 5806159509355, 66190218423943 / 69673914112260], ![5806159512189 / 5806159509355, 595711965642527 / 69673914112260]], cBefore := ![3, 1], cAfter := ![46 / 15, 17 / 15] }
  dBefore := ![1, 1], dAfter := ![114961958250637 / 69673914112260, 59222827030013 / 69673914112260]
  eBefore := ![1, 1, 1, 1], eAfter := ![21925542991 / 31814572654, 21925542991 / 31814572654, 131553257945 / 190887435924, 40523811902 / 47721858981]
  dHanded := none }

def full_record_at_delta_run_clojure : Bool := true
def full_record_at_delta_counts_clojure : Bool := true

theorem full_record_at_delta_run : fullRecordAtDelta.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = full_record_at_delta_run_clojure := by decide +kernel

theorem full_record_at_delta_counts : decide (fullRecordAtDelta.QCountsValid (1180008941946211 / 7042986776985600)) = full_record_at_delta_counts_clojure := by decide +kernel

theorem full_record_at_delta_full : fullRecordAtDelta.check (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = true := by decide +kernel

def full_record_counts_at_zero_run_clojure : Bool := true
def full_record_counts_at_zero_counts_clojure : Bool := true

theorem full_record_counts_at_zero_run : fullRecordCountsAtZero.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = full_record_counts_at_zero_run_clojure := by decide +kernel

theorem full_record_counts_at_zero_counts : decide (fullRecordCountsAtZero.QCountsValid (0)) = full_record_counts_at_zero_counts_clojure := by decide +kernel

def swapped_rates_run_clojure : Bool := true
def swapped_rates_counts_clojure : Bool := false

theorem swapped_rates_run : fullRecordSwappedEtaAAndEtaC.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = swapped_rates_run_clojure := by decide +kernel

theorem swapped_rates_counts : decide (fullRecordSwappedEtaAAndEtaC.QCountsValid (0)) = swapped_rates_counts_clojure := by decide +kernel

def changed_c_after_run_clojure : Bool := true
def changed_c_after_counts_clojure : Bool := false

theorem changed_c_after_run : fullRecordChangedCAfter.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = changed_c_after_run_clojure := by decide +kernel

theorem changed_c_after_counts : decide (fullRecordChangedCAfter.QCountsValid (0)) = changed_c_after_counts_clojure := by decide +kernel

def smoothing_trust_boundary_run_clojure : Bool := true
def smoothing_trust_boundary_counts_clojure : Bool := true

theorem smoothing_trust_boundary_run : fullRecordSmoothingTrustBoundary.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = smoothing_trust_boundary_run_clojure := by decide +kernel

theorem smoothing_trust_boundary_counts : decide (fullRecordSmoothingTrustBoundary.QCountsValid (0)) = smoothing_trust_boundary_counts_clojure := by decide +kernel

def step1_observation_changed_run_clojure : Bool := false
def step1_observation_changed_counts_clojure : Bool := true

theorem step1_observation_changed_run : fullRecordStep1ObservationChanged.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = step1_observation_changed_run_clojure := by decide +kernel

theorem step1_observation_changed_counts : decide (fullRecordStep1ObservationChanged.QCountsValid (0)) = step1_observation_changed_counts_clojure := by decide +kernel

def handed_different_run_clojure : Bool := false
def handed_different_counts_clojure : Bool := true

theorem handed_different_run : fullRecordHandedDifferent.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = handed_different_run_clojure := by decide +kernel

theorem handed_different_counts : decide (fullRecordHandedDifferent.QCountsValid (0)) = handed_different_counts_clojure := by decide +kernel

def handed_not_distribution_run_clojure : Bool := false
def handed_not_distribution_counts_clojure : Bool := true

theorem handed_not_distribution_run : fullRecordHandedNotDistribution.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 1125899906842624) 64 = handed_not_distribution_run_clojure := by decide +kernel

theorem handed_not_distribution_counts : decide (fullRecordHandedNotDistribution.QCountsValid (0)) = handed_not_distribution_counts_clojure := by decide +kernel

def delta_l_zero_run_clojure : Bool := false
def delta_l_zero_counts_clojure : Bool := true

theorem delta_l_zero_run : fullRecordDeltaLZero.checkRun (1180008941946211 / 7042986776985600) (0) 64 = delta_l_zero_run_clojure := by decide +kernel

theorem delta_l_zero_counts : decide (fullRecordDeltaLZero.QCountsValid (0)) = delta_l_zero_counts_clojure := by decide +kernel

def delta_l_halved_run_clojure : Bool := false
def delta_l_halved_counts_clojure : Bool := true

theorem delta_l_halved_run : fullRecordDeltaLHalved.checkRun (1180008941946211 / 7042986776985600) (47200342077659 / 2251799813685248) 64 = delta_l_halved_run_clojure := by decide +kernel

theorem delta_l_halved_counts : decide (fullRecordDeltaLHalved.QCountsValid (0)) = delta_l_halved_counts_clojure := by decide +kernel

-- END GENERATED GENERIC RUN CHECK

end DarkTower.WarMachine.GenericRunCheck
