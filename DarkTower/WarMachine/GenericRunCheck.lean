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

theorem record_at_delta_agrees : recordAtDelta.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = true := by decide +kernel

def record_at_smaller_delta_agrees_clojure : Bool := false

theorem record_at_smaller_delta_agrees : recordAtSmallerDelta.checkRun (381817667198067867 / 2251799813685248000) (47200342077659 / 1125899906842624) 64 = false := by decide +kernel

def posterior_step2_changed_agrees_clojure : Bool := false

theorem posterior_step2_changed_agrees : recordPosteriorStep2Changed.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = false := by decide +kernel

def log_step1_changed_lean_refuses_clojure : Bool := true

theorem log_step1_changed_lean_refuses : recordLogStep1Changed.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = false := by decide +kernel

/-- Clojure accepts this changed top-level log, but Lean checks and refuses it. -/
theorem log_step1_changed_lean_refuses_disagrees : recordLogStep1Changed.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 ≠ log_step1_changed_lean_refuses_clojure := by decide +kernel

def early_test_at_bound_agrees_clojure : Bool := false

theorem early_test_at_bound_agrees : recordEarlyTestAtBound.checkRun (382199867065133 / 2251799813685248) (47200342077659 / 1125899906842624) 64 = false := by decide +kernel

-- END GENERATED GENERIC RUN CHECK

end DarkTower.WarMachine.GenericRunCheck
