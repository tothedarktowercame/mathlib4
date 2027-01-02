import DarkTower.WarMachine.ChanceReading
import DarkTower.WarMachine.LifecycleCostLearning
import DarkTower.WarMachine.SituatedHandOver

/-!
# The starting belief on an untried row

One pool across missions. A finer pool could use the pattern and its
revision, hole type or mission. The seed and the proposed guard are
provisional (claude-67). This file does not change a live choice.

Only the two unprobed states have initial support. Count the smoothed
truth of the first accepted judgment on a fresh row. Use the final reading
after any rebuttal. Both diagnoses leave this reading in the claim update;
statement fault can separately change the typing belief. An unmeasured
first judgment consumes the row but adds no evidence. The guard affects
the next model, not the counts or a recorded belief.
-/

namespace DarkTower.WarMachine.LifecycleStartLearning
open DarkTower.AIF LifecycleTurn LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstStep (obs stopG)
open LifecycleClick (Action SavedOn)
open LifecycleHoleAttemptCost (CostMass)
open SituatedTypingChoice.Forecast (chance pass passing adequateValue)
open scoped Classical
noncomputable section

/-- The provisional lower bound for live readings. -/
abbrev startFloor : ℚ := 1/5

/-- Strength, initial chance and lower bound. -/
def settings : ℚ × ℚ × ℚ := (10, provisional.adequacy, startFloor)

structure Counts where
  yes : ℚ
  no : ℚ
  yesPos : 0 < yes
  noPos : 0 < no

def seed : Counts :=
  ⟨settings.1 * settings.2.1, settings.1 * (1 - settings.2.1),
    by norm_num [settings, provisional], by norm_num [settings, provisional]⟩

def Counts.total (c : Counts) := c.yes + c.no
def Counts.raw (c : Counts) := c.yes / c.total
def Counts.startWith (c : Counts) (lower : ℚ) := max lower (ChanceReading.down c.raw)

def Counts.start (c : Counts) := c.startWith startFloor

theorem positive (c : Counts) : 0 < c.total := add_pos c.yesPos c.noPos

theorem rawBounds (c : Counts) : 0 < c.raw ∧ c.raw < 1 :=
  ⟨div_pos c.yesPos (positive c), (div_lt_one (positive c)).mpr
    (lt_add_of_pos_right _ c.noPos)⟩

theorem atLeastFloor (c : Counts) : startFloor ≤ c.start := le_max_left _ _

theorem roundAfterFloor (c : Counts) :
    c.start = ChanceReading.down (max startFloor c.raw) := by
  change max (1/5 : ℚ) (ChanceReading.down c.raw) = _
  rw [← ChanceReading.fifth, ← Monotone.map_max ChanceReading.monotone]

theorem startError (c : Counts) (unclamped : startFloor ≤ c.raw) :
    c.start ≤ c.raw ∧ c.raw - c.start < 1 / ChanceReading.denominator :=
  ⟨max_le unclamped (ChanceReading.error c.raw).1,
    lt_of_le_of_lt (sub_le_sub_left (le_max_right _ _) _) (ChanceReading.error c.raw).2⟩

theorem bounds (c : Counts) : 0 < c.start ∧ c.start < 1 := by
  exact ⟨lt_of_lt_of_le (by norm_num [startFloor]) (atLeastFloor c),
    max_lt (by norm_num [startFloor]) ((ChanceReading.error c.raw).1.trans_lt (rawBounds c).2)⟩

theorem initialValue : seed.total = 10 ∧ seed.raw = 1/2 ∧ seed.start = 1/2 := by decide +kernel

def Counts.vector (c : Counts) : ClaimTruth → ℝ
  | .holds => c.yes
  | .fails => c.no

theorem normalized (c : Counts) :
    c.vector .holds / ∑ t, c.vector t = (c.raw : ℝ) := by
  simp [Counts.vector,Counts.raw,Counts.total,
    show (Finset.univ : Finset ClaimTruth) = {.holds,.fails} by decide]

/-- The measured claim update at the prior used on this particular row. -/
def estimate (b : ℚ) (v : ObservationValue) := LifecycleClick.update b v

theorem estimateBounds (b : ℚ) (hb : 0 ≤ b) (hi : b ≤ 1) (v : ObservationValue) :
    0 ≤ estimate b v ∧ estimate b v ≤ 1 := by
  cases v <;> norm_num [estimate,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument,
    show ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  all_goals
    constructor
    · apply div_nonneg <;> linarith
    · apply (div_le_one (by linarith)).mpr
      linarith

theorem firstReadings : estimate (1/2) .recordedMismatch = 1/10 ∧
    estimate (1/2) .passingWitness = 9/10 := by
  norm_num [estimate,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument,
    show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def addAt (c : Counts) (p : ℚ) (v : ObservationValue) (lo : 0 ≤ p) (hi : p ≤ 1) : Counts :=
  let q := estimate p v
  let h := estimateBounds p lo hi v
  ⟨c.yes + q, c.no + (1-q), add_pos_of_pos_of_nonneg c.yesPos h.1,
    add_pos_of_pos_of_nonneg c.noPos (sub_nonneg.mpr h.2)⟩

def add (c : Counts) (v : ObservationValue) : Counts :=
  addAt c c.start v (bounds c).1.le (bounds c).2.le

theorem addTotal (c : Counts) (v : ObservationValue) : (add c v).total = c.total + 1 := by
  simp only [Counts.total,add,addAt]
  ring

def reading (b : ℚ) (v : ObservationValue) : ClaimTruth → ℝ
  | .holds => estimate b v
  | .fails => 1 - (estimate b v : ℝ)

theorem learning (c : Counts) (v : ObservationValue) :
    (add c v).vector = initialPriorLearning c.vector (reading c.start v) := by
  funext t
  cases t <;> simp [Counts.vector,initialPriorLearning,reading,add,addAt]

def Counts.params (c : Counts) : DirichletLearning.DirichletParams ClaimTruth Unit :=
  ⟨fun t _ => c.vector t, by
    intro t _
    cases t
    · change 0 < (c.yes : ℝ)
      exact_mod_cast c.yesPos
    · change 0 < (c.no : ℝ)
      exact_mod_cast c.noPos⟩

theorem oneColumn (c : Counts) (v : ObservationValue) :
    (add c v).params = DirichletLearning.step c.params (reading c.start v, fun _ => 1)
      (by
        intro t
        have h := estimateBounds c.start (bounds c).1.le (bounds c).2.le v
        cases t
        · change 0 ≤ (estimate c.start v : ℝ)
          exact_mod_cast h.1
        · exact sub_nonneg.mpr (by exact_mod_cast h.2))
      (fun _ => zero_le_one) := by
  apply DirichletLearning.ext
  intro t _
  change (add c v).vector t = c.vector t + reading c.start v t * 1
  rw [learning, mul_one]
  rfl

/-- The identity is a mission and a row in it, not a row name alone. -/
abbrev Key := String × String

structure Receipt where
  key : Key
  mark : Option LifecycleCostLearning.Receipt
  verdict : ObservationValue

structure Table where
  counts : Counts
  seen : Finset Key
  used : Finset String
  omitted : ℕ

def initial : Table := ⟨seed,∅,∅,0⟩

def update (t : Table) (r : Receipt) : Table :=
  if r.key ∈ t.seen then t else
  let next := {t with seen := insert r.key t.seen}
  match r.mark with
  | none => {next with omitted := t.omitted + 1}
  | some m =>
    if m.id ∈ t.used then {next with omitted := t.omitted + 1} else
    let used := {next with used := insert m.id t.used}
    if m.kind = .attemptFill ∧ m.level.isSome then
      {used with counts := add t.counts r.verdict}
    else {used with omitted := t.omitted + 1}

theorem seenAfter (t : Table) (r : Receipt) : r.key ∈ (update t r).seen := by
  by_cases h : r.key ∈ t.seen
  · simp [update,h]
  cases e : r.mark with
  | none => simp [update,h,e]
  | some m => simp [update,h,e]; split_ifs <;> simp

theorem once (t : Table) (r : Receipt) : update (update t r) r = update t r :=
  if_pos (seenAfter t r)

theorem firstOnly (t : Table) (r u : Receipt) (h : u.key = r.key) :
    update (update t r) u = update t r :=
  if_pos (h.symm ▸ seenAfter t r)

theorem unmeasured (t : Table) (r : Receipt) (h : r.mark.bind LifecycleCostLearning.Receipt.level = none) :
    (update t r).counts = t.counts := by
  cases e : r.mark with
  | none => simp [update,e]; split <;> rfl
  | some m =>
    simp [e] at h
    simp [update,e,h]
    split_ifs <;> rfl

theorem measured (t : Table) (key : Key) (m : LifecycleCostLearning.Receipt)
    (v : ObservationValue) (new : key ∉ t.seen) (unused : m.id ∉ t.used)
    (kind : m.kind = .attemptFill) (level : m.level.isSome) :
    (update t ⟨key,some m,v⟩).counts = add t.counts v := by
  simp [update,new,unused,kind,level]

def carry (t : Table) (rs : List Receipt) := rs.foldl update t

theorem betweenClicks (t : Table) (xs ys : List Receipt) :
    carry t (xs ++ ys) = carry (carry t xs) ys := List.foldl_append

/-- The current constructor stores the initial half. For this reader
the new row would have to be marked fresh at birth, before a belief
has been recorded. No stored half is evidence of freshness. -/
theorem storedAtBirth (x : LifecycleStart.StartInput) :
    (LifecycleStart.row x).belief = some (1/2) := rfl

section Saved
variable {V : Type} [Fintype V] [DecidableEq V]

def recorded (s : SavedOn V) (id : String) :=
  (s.mission.rows.find? fun r => r.hole.id == id).bind LifecycleHoleRows.Row.belief

def prior (c : Counts) (s : SavedOn V) (id : String) := (recorded s id).getD c.start

theorem keeps (c : Counts) (s : SavedOn V) (id : String) (b : ℚ)
    (h : recorded s id = some b) : prior c s id = b := by simp [prior,h]

theorem fresh (c : Counts) (s : SavedOn V) (id : String)
    (h : recorded s id = none) : prior c s id = c.start := by simp [prior,h]

theorem atStartStored (s : SavedOn V) (id : String) :
    prior seed s id = LifecycleClick.storedPrior s id := by
  rw [prior,initialValue.2.2]
  rfl

theorem atStart (s : SavedOn V) (id : String) (plain : LifecycleClick.chanceReading s = none) :
    prior seed s id = LifecycleClick.prior s (.attemptFill id) :=
  (atStartStored s id).trans (LifecycleClick.priorWithoutReading s id plain).symm

/-- The fields the click already provides for each move. Keep the
reader below WholeClick so its driver can use the table. -/
structure Move (V : Type) [Fintype V] [DecidableEq V] where
  action : Action
  before : SavedOn V
  after : SavedOn V
  receipt : Option LifecycleCostLearning.Receipt

/-- Only the accepted, final fill reading counts. Subsequent
entries in the same move can record a separate part judgment. -/
def Move.verdict (m : Move V) : Option ObservationValue :=
  match m.action, m.after.trail[m.before.trail.length]? with
  | .attemptFill _, some (.fill _ o ..) => some o.value
  | _, _ => none

/-- A saved prior of 1/2 alone cannot distinguish a fresh row from one
already judged. Read the row before the move and the first new entry. -/
def read (m : Move V) : Option Receipt := do
  let .attemptFill id := m.action | none
  let row ← m.before.mission.rows.find? fun r => r.hole.id == id
  if row.belief.isSome then none else
    let v ← m.verdict
    return ⟨(m.before.mission.entry.id,id),m.receipt,v⟩

def replay (t : Table) (moves : List (Move V)) :=
  carry t (moves.filterMap read)

theorem quiet (m : Move V) (h : m.verdict = none) :
    read m = none := by
  cases a : m.action <;> simp [read,a,h]

theorem firstJudgment (id : String) (m : Move V)
    (a : m.action = .attemptFill id) (row : LifecycleHoleRows.Row)
    (found : (m.before.mission.rows.find? fun r => r.hole.id == id) = some row)
    (freshRow : row.belief = none) (v : ObservationValue) (result : m.verdict = some v) :
    read m = some ⟨(m.before.mission.entry.id,id),m.receipt,v⟩ := by
  simp [read,a,found,freshRow,result]

theorem noSecond (id : String) (m : Move V)
    (a : m.action = .attemptFill id) (b : ℚ)
    (old : recorded m.before id = some b) : read m = none := by
  unfold recorded at old
  cases e : (m.before.mission.rows.find? fun r => r.hole.id == id) with
  | none => simp [e] at old
  | some r => simp [e] at old; simp [read,a,e,old]

theorem replayCut (t : Table) (xs ys : List (Move V)) :
    replay t (xs ++ ys) = replay (replay t xs) ys := by
  rw [replay,List.filterMap_append,betweenClicks]
  rfl

def requestChance (c : Counts) (s : SavedOn V) (id : String) :=
  chance 1 (SituatedHandOver.bound (LifecycleClick.typingBelief s id)) c.start

def added (c : Counts) := chance 1 provisional.adequacy c.start

theorem initialForecast (s : SavedOn V) (id : String) :
    requestChance seed s id = SituatedHandOver.requestChance s id ∧
    added seed = SituatedHandOver.added := by
  rw [requestChance,added,initialValue.2.2]
  exact ⟨rfl,rfl⟩

theorem freshForecast (c : Counts) :
    added c = 1/2 * (1/10 + 4/5 * (c.start : ℝ)) := by
  norm_num [added,chance,adequateValue,passing,provisional]

end Saved

section Failures

/-- Raw, before the guard. Use the actual updating instrument at each
new start. The counts are positive even on an indefinitely long run. -/
def failed (c : Counts) : Counts :=
  let q := estimate c.raw .recordedMismatch
  let h := estimateBounds c.raw (rawBounds c).1.le (rawBounds c).2.le .recordedMismatch
  ⟨c.yes + q, c.no + (1-q), add_pos_of_pos_of_nonneg c.yesPos h.1,
    add_pos_of_pos_of_nonneg c.noPos (sub_nonneg.mpr h.2)⟩

def sequence : ℕ → Counts
  | 0 => seed
  | n+1 => failed (sequence n)

theorem totalAt (n : ℕ) : (sequence n).total = 10 + n := by
  induction n with
  | zero => simpa [sequence] using initialValue.1
  | succ n ih =>
    rw [sequence, Nat.cast_succ,← add_assoc,← ih]
    simp only [Counts.total,failed]
    ring

theorem miss (x : ℚ) : estimate x .recordedMismatch = x / (9 - 8*x) := by
  simp only [estimate,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument,
    if_neg (show ObservationValue.recordedMismatch ≠ .passingWitness by decide)]
  rw [show (1-9/10:ℚ)*x + (1-(1-9/10))*(1-x) = (9-8*x)/10 by ring,
    show (1-9/10:ℚ)*x = x/10 by ring,div_div_div_cancel_right₀ (by norm_num)]

def next (n : ℕ) (b : ℚ) := ((10+n)*b + b/(9-8*b)) / (11+n)

theorem recurrence (n : ℕ) : (sequence (n+1)).raw = next n (sequence n).raw := by
  let t := sequence n
  have ht : t.total = 10 + n := totalAt n
  have hy : t.yes = (10+n)*t.raw := by
    rw [← ht,Counts.raw,mul_div_cancel₀ _ (positive t).ne']
  have ht' : (failed t).total = 11 + n := by
    have e : (failed t).total = t.total + 1 := by simp only [Counts.total,failed]; ring
    rw [e,ht]
    ring
  change (failed t).raw = next n t.raw
  rw [Counts.raw,ht',next,← hy]
  simp [failed,miss]

theorem increasing (n : ℕ) {u v : ℚ} (h : u ≤ v) (_hu : 0 ≤ u) (hv : v ≤ 1) :
    next n u ≤ next n v := by
  have a : 0 < 9-8*u := by linarith
  have b : 0 < 9-8*v := by linarith
  unfold next
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
  rw [div_le_div_iff₀ a b]
  linarith

theorem falling (n : ℕ) : (sequence (n+1)).raw ≤ (sequence n).raw := by
  rw [recurrence, next, div_le_iff₀ (by positivity)]
  let b := (sequence n).raw
  have h : b / (9-8*b) ≤ b := by
    have hb := rawBounds (sequence n)
    change 0 < b ∧ b < 1 at hb
    rw [div_le_iff₀ (by linarith : 0 < 9-8*b)]
    nlinarith
  change (10+(n:ℚ))*b + b/(9-8*b) ≤ b*(11+(n:ℚ))
  linarith

/-- A rational enclosure of the recurrence. The endpoints have six
decimal places. Check every transition, including the first one. -/
def grid : List (ℕ × ℕ) :=
  [(500000,500000), (463636,463637), (432302,432304), (405048,405051),
    (381139,381143), (359999,360004), (341175,341181), (324306,324313),
    (309101,309109), (295324,295333), (282782,282792), (271314,271325),
    (260787,260798), (251088,251100), (242122,242135), (233808,233821),
    (226076,226090), (218867,218881), (212128,212143), (205814,205830),
    (199886,199903), (194309,194326), (189052,189069), (184088,184105),
    (179392,179410), (174944,174962), (170723,170742), (166713,166732),
    (162898,162917), (159263,159283), (155796,155817)]

def lo (n : ℕ) : ℚ := ((grid[n]?.getD (0,0)).1 : ℚ) / 1000000
def hi (n : ℕ) : ℚ := ((grid[n]?.getD (0,0)).2 : ℚ) / 1000000

theorem steps : ∀ i : Fin 30, 0 ≤ lo i ∧ hi i ≤ 1 ∧
    lo (i.val+1) ≤ next i (lo i) ∧ next i (hi i) ≤ hi (i.val+1) := by
  decide +kernel

theorem enclosed (n : ℕ) (h : n ≤ 30) :
    lo n ≤ (sequence n).raw ∧ (sequence n).raw ≤ hi n := by
  induction n with
  | zero => rw [sequence,initialValue.2.1]; decide +kernel
  | succ n ih =>
    have e := steps ⟨n,h⟩
    obtain ⟨l,u⟩ := ih (by omega)
    rw [recurrence]
    exact ⟨e.2.2.1.trans (increasing n l e.1 (rawBounds _).2.le),
      (increasing n u (rawBounds _).1.le e.2.1).trans e.2.2.2⟩

theorem through28 (n : ℕ) (h : n ≤ 28) : 162898/1000000 ≤ (sequence n).raw :=
  (show 162898/1000000 ≤ lo 28 by decide +kernel).trans
    ((enclosed 28 (by decide)).1.trans (antitone_nat_of_succ_le (f := fun n => (sequence n).raw) falling h))

theorem from29 (n : ℕ) (h : 29 ≤ n) : (sequence n).raw ≤ 159283/1000000 :=
  (antitone_nat_of_succ_le (f := fun n => (sequence n).raw) falling h).trans
    ((enclosed 29 (by decide)).2.trans (by decide +kernel))

/-- The earlier exact model used the one-sixth guard. -/
theorem followsRaw (n : ℕ) (h : n ≤ 27) : max (1/6 : ℚ) (sequence n).raw = (sequence n).raw := by
  have m := (enclosed 27 (by decide)).1.trans (antitone_nat_of_succ_le (f := fun n => (sequence n).raw) falling h)
  exact max_eq_right ((show (1/6 : ℚ) ≤ lo 27 by decide +kernel).trans m)

theorem guardAt28 : max (1/6 : ℚ) (sequence 28).raw = 1/6 := by
  have h := (enclosed 28 (by decide)).2
  exact max_eq_left (h.trans (by decide +kernel))

/-- The measured miss recurrence uses the same rounded prior as a click. -/
def missSequence : ℕ → Counts
  | 0 => seed
  | n+1 => add (missSequence n) .recordedMismatch

theorem actualPrefix (n : ℕ) :
    (List.replicate n ObservationValue.recordedMismatch).foldl add seed = missSequence n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    rfl

theorem missStartsFall (n : ℕ) : (missSequence (n+1)).start ≤ (missSequence n).start := by
  let c := missSequence n
  let p := c.start
  have positiveP : 0 ≤ p := (bounds c).1.le
  have within : p < 1 := (bounds c).2
  have est : estimate p .recordedMismatch ≤ p := by
    rw [miss,div_le_iff₀ (by linarith : 0 < 9-8*p)]
    nlinarith [mul_nonneg positiveP (sub_nonneg.mpr within.le)]
  have total : (add c .recordedMismatch).total = c.total + 1 := addTotal _ _
  have expanded : (add c .recordedMismatch).raw =
      (c.yes + estimate p .recordedMismatch) / (c.total + 1) := by
    unfold Counts.raw
    rw [total]
    rfl
  have relation : c.yes = c.raw * c.total := by
    rw [Counts.raw,div_mul_cancel₀ _ (positive c).ne']
  have next : (add c .recordedMismatch).raw ≤ max c.raw p := by
    rw [expanded,div_le_iff₀ (by linarith [positive c]),relation, mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (positive c).le)
      (est.trans (le_max_right _ _))
  change (add c .recordedMismatch).start ≤ p
  apply max_le (atLeastFloor c)
  by_cases unclamped : startFloor ≤ c.raw
  · have le := (startError c unclamped).1
    rw [max_eq_left le] at next
    exact (ChanceReading.monotone next).trans (le_max_right _ _)
  · rw [max_eq_right (le_trans (le_of_not_ge unclamped) (atLeastFloor c))] at next
    exact (ChanceReading.error _).1.trans next


end Failures
section Scores

def price (b : ℚ) : ℝ :=
  let q := LifecycleClick.attemptChance b
  q * Real.log (q * (33/8)) + (1-q) * Real.log ((1-q) * 33) -
    (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem comparison (b : ℚ) : LifecycleClick.wins b ↔ price b < stopG := by
  have stop := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at stop
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at stop
  rw [LifecycleClick.wins,LifecycleClick.attemptScore,
    show LifecycleClick.direct provisional.adequacy = LifecycleFirstStep.base provisional from
      LifecycleClick.half,stop,EReal.coe_lt_coe_iff]
  rfl

theorem starting (b : ℚ) : LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) b ↔
    price b < stopG := (LifecycleClick.startWin b).trans (comparison b)

/-- A short atanh sum with a certified remainder. The dyadic factor
keeps the series argument small. -/
private theorem bracket (x u : ℝ) (j : ℤ) (v : ℝ)
    (hx : x = 2^j * ((1+u)/(1-u))) (hu : |u| < 1)
    (hj : |(j:ℝ)| ≤ 6)
    (hv : |j * (0.6931471805:ℝ) + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v| +
      2 * (|u|^11/(1-u^2)) < 0.00000008) :
    |Real.log x - v| < 0.00000009 := by
  have hz : (1+u)/(1-u) ≠ 0 := div_ne_zero (by linarith [(abs_lt.mp hu).1])
    (by linarith [(abs_lt.mp hu).2])
  rw [hx,Real.log_mul (by positivity) hz,Real.log_zpow]
  have h := Real.sum_range_sub_log_div_le hu 5
  have b : |Real.log 2 - 0.6931471805| ≤ 0.000000001 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have d := mul_le_mul hj b (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at d
  rw [abs_le] at d h
  rw [abs_lt]
  have e := le_abs_self ((j:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  have f := neg_le_abs ((j:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  norm_num only [show 2*5+1 = 11 from rfl] at h
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem prices :
    price (162898/1000000) < stopG ∧ stopG < price (159283/1000000) ∧
    stopG - 1/80 < price (1/6) ∧ price (1/6) < stopG := by
  have a := bracket (9/10) (-1/19) 0 (-0.105360516) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have b := bracket (1/10) (-1/9) (-3) (-2.302585093) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have c := bracket (33/2) (1/65) 4 2.803360381 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have d := bracket (143949/625000 * (33/8)) (-249683/9750317) 0 (-0.05122656) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have e := bracket ((1-143949/625000)*33) (-4125317/35874683) 5 3.2347292 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have f := bracket (284283/1250000 * (33/8)) (-618661/19381339) 0 (-0.06386259) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have g := bracket ((1-284283/1250000)*33) (-8131339/71868661) 5 3.238479562 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h := bracket (7/30 * (33/8)) (-3/157) 0 (-0.038221213) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have i := bracket ((1-7/30)*33) (-67/573) 5 3.2308044 (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at a b c d e f g h i
  norm_num [price,stopG,LifecycleClick.attemptChance,LifecycleClick.clampBelief,passing] at *
  exact ⟨by linarith only [a,b,c,d,e],by linarith only [a,b,c,f,g],
    by linarith only [a,b,c,h,i],by linarith only [a,b,c,h,i]⟩

theorem line (n : ℕ) :
    LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) (sequence n).raw ↔ n < 29 := by
  rw [LifecycleClick.startWin]
  constructor
  · intro h
    by_contra hn
    have e := LifecycleClick.monotoneWin (from29 n (by omega)) h
    exact (comparison _ |>.mp e).not_ge prices.2.1.le
  · intro h
    exact LifecycleClick.monotoneWin (through28 n (by omega)) ((comparison _).mpr prices.1)

theorem guard (c : Counts) : LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) c.start := by
  rw [LifecycleClick.startWin]
  exact LifecycleClick.monotoneWin ((le_trans (show (1/6 : ℚ) ≤ startFloor by norm_num [startFloor]) (atLeastFloor c))) ((comparison _).mpr prices.2.2.2)

theorem highCost :
    ¬ LifecycleCostLearning.wins (LifecycleCostLearning.Example.after ["one"]).counts (1/6) := by
  have h := LifecycleCostLearning.Example.charged ["one"] 1 (by intro k; cases k <;> decide)
  rw [LifecycleCostLearning.wins,LifecycleCostLearning.attemptCost,LifecycleCostLearning.stopCost,
    h.1,h.2,show LifecycleCostLearning.fixedDirect (1/6) = LifecycleClick.direct (1/6) from rfl,
    LifecycleClick.attemptScore,show LifecycleCostLearning.fixedDirect provisional.adequacy =
      LifecycleFirstStep.base provisional from LifecycleCostLearning.fixedHalf]
  have s := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at s
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at s
  rw [s,← EReal.coe_add,← EReal.coe_add,EReal.coe_lt_coe_iff]
  change ¬ (price (1/6) + _ < _)
  norm_num
  linarith [prices.2.2.1,Real.log_two_gt_d9]

end Scores

section Smoothed
open ExactBeliefTrajectory PolicyRollout
variable (c : Counts) (w r : CostMass) (k : CostBucket) (v : ObservationValue)

def run := LifecycleCostLearning.direct w r c.start

def observations (k : CostBucket) (v : ObservationValue) : ℕ → SliceObservation
  | 0 => (none,.low)
  | _+1 => (some v,k)

theorem atZero (hr : 0 < r.mass .low) :
    (run c w r).beliefUnder (observations k v) attemptPolicy 0 =
      some (initialBeliefAsBelief (run c w r).gen.model) :=
  step_zero_belief_eq_initial provisional.instrument w.mass r.mass w.nonneg w.sum_one
    r.nonneg r.sum_one _ _ _ provisional.preference .low hr

theorem states : (Finset.univ : Finset SliceState) =
    {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} := by decide

theorem policies (π : Policy SliceAction 1) : π = attemptPolicy ∨ π = returnPolicy := by
  have h : π = fun _ => π 0 := by
    funext i
    rw [show i = 0 by omega]
  rw [h]
  cases π 0
  · exact Or.inl rfl
  · exact Or.inr rfl

def evidenceMass (c : Counts) (v : ObservationValue) :=
  let b := (c.start : ℝ)
  instrumentLikelihood provisional.instrument .holds v * b +
    instrumentLikelihood provisional.instrument .fails v * (1-b)

theorem possible : 0 < evidenceMass c v := by
  have h : 0 < (c.start : ℝ) ∧ (c.start : ℝ) < 1 := by exact_mod_cast bounds c
  have p := instrumentLikelihood_positive_of_lt_one provisional.instrument
    (by norm_num [provisional,LifecycleTurn.Examples.instrument])
  exact add_pos (mul_pos (p _ _) h.1) (mul_pos (p _ _) (sub_pos.mpr h.2))

theorem mass (π : Policy SliceAction 1) :
    let x := run c w r
    observationProbability x.gen.model.A (x.gen.model.B (x.actionAt π 0))
      (some v,k) x.gen.model.q₀ = if π = attemptPolicy then evidenceMass c v * w.mass k else 0 := by
  have hb : max 0 (min 1 c.start) = c.start :=
    (congrArg (max 0) (min_eq_right (bounds c).2.le)).trans (max_eq_right (bounds c).1.le)
  rcases policies π with rfl | rfl <;>
    simp [observationProbability, predictedState, Trial.actionAt, policySeq, attemptPolicy,
      returnPolicy, run,LifecycleCostLearning.direct, trial, generativeModel, forwardModel,
      LifecycleTurnModel.transition, LifecycleTurnModel.initial, LifecycleTurnModel.likelihood, adapterLikelihood, states, hb, evidenceMass]
  · ring
  · intro h
    have e := congrFun h 0
    cases e

theorem heard (hr : 0 < r.mass .low) (hk : 0 < w.mass k) (π : Policy SliceAction 1) :
    (run c w r).beliefUnder (observations k v) π 1 = none ↔ π ≠ attemptPolicy := by
  let x := run c w r
  rw [Trial.beliefUnder,Trial.beliefUnder_zero _ _ π attemptPolicy,atZero c w r k v hr,
    Option.bind_some,bayesUpdate_eq_none_iff]
  change observationProbability x.gen.model.A (x.gen.model.B (x.actionAt π 0))
    (some v,k) x.gen.model.q₀ = 0 ↔ _
  rw [mass]
  have hw : 0 < (w.mass k : ℝ) := by exact_mod_cast hk
  by_cases e : π = attemptPolicy
  · simp [e,(mul_pos (possible c v) hw).ne']
  · simp [e]

/-- At the end of the one-step trial only the attempt can have
produced a judgment. Its finite free energy gives it positive weight. -/
theorem posterior (hr : 0 < r.mass .low) (hk : 0 < w.mass k) (π : Policy SliceAction 1) :
    let x := run c w r
    x.softPosteriorAt x.gen.model.A x.gen.model.A_nonneg (pointStream (observations k v))
      x.betaPrior 1 π = if π = attemptPolicy then 1 else 0 := by
  let x := run c w r
  let o := observations k v
  let F := fun p => x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) p 1
  let G := fun p => x.gFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o)) p 1
  let weight := extendedPolicyWeight x.betaPrior x.gen.E F G
  have gone (p : Policy SliceAction 1) (h : p ≠ attemptPolicy) : weight p = 0 := by
    apply extendedPolicyWeight_top
    rw [show F p = _ from x.softFreeEnergy_point o p 1]
    exact x.freeEnergy_of_beliefUnder_none o p 1 ((heard c w r k v hr hk p).mpr h)
  have keep : x.beliefUnder o attemptPolicy 1 ≠ none :=
    fun e => (heard c w r k v hr hk _ |>.mp e) rfl
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp keep
  have g : G attemptPolicy = 0 := by
    simp [G,Trial.gFrom,x.softBeliefUnder_point,hs]
  have f : F attemptPolicy = (x.freeEnergy o attemptPolicy 1).toReal := by
    rw [show F attemptPolicy = _ from x.softFreeEnergy_point o attemptPolicy 1]
    exact (EReal.coe_toReal (x.freeEnergy_ne_top_of_beliefUnder_some o _ _ hs)
      (x.freeEnergy_ne_bot o _ _)).symm
  have live : weight attemptPolicy = ENNReal.ofReal (Real.exp (-(x.freeEnergy o attemptPolicy 1).toReal)) := by
    unfold weight
    rw [extendedPolicyWeight,g,f]
    simp [← EReal.coe_neg,EReal.exp_coe,show x.gen.E.weight attemptPolicy = 1 from rfl]
  change (weight π / ∑ p, weight p).toReal = _
  rw [Finset.sum_eq_single attemptPolicy (fun p _ h => gone p h) (by simp)]
  by_cases h : π = attemptPolicy
  · rw [if_pos h,h,live,ENNReal.div_self (by positivity) ENNReal.ofReal_ne_top]
    simp
  · rw [if_neg h,gone π h]
    simp

/-- At zero the unprobed truth survives the first observation. At
one the observed cost is independent of that truth, so both cost
factors cancel in smoothing. -/
theorem smoothed (hr : 0 < r.mass .low) (hk : 0 < w.mass k) (t : ClaimTruth) :
    let x := run c w r
    x.softSmoothedMassUpTo x.gen.model.A (pointStream (observations k v))
      1 attemptPolicy 0 (t,.notProbed) = reading c.start v t := by
  let x := run c w r
  let o := observations k v
  let L := Trial.streamLikelihood x.gen.model.A (pointStream o)
  let B := fun i => x.gen.model.B (x.actionAt attemptPolicy i)
  let q := x.gen.model.q₀
  have l (s : SliceState) (i : ℕ) : L s i = x.gen.model.A s (o i) :=
    softLikelihood_point _ _ _
  have hb : max 0 (min 1 c.start) = c.start :=
    (congrArg (max 0) (min_eq_right (bounds c).2.le)).trans (max_eq_right (bounds c).1.le)
  have a (s : SliceState) : Smoothing.fwd L B q id 0 s * Smoothing.bwd L B id 1 0 s =
      (r.mass .low : ℝ) * LifecycleTurnModel.initial c.start s *
        (instrumentLikelihood provisional.instrument s.1 v * w.mass k) := by
    rcases s with ⟨u,p⟩
    cases p <;> simp [Smoothing.fwd,Smoothing.bwd,l,B,q,o,observations,Trial.actionAt,
      policySeq,attemptPolicy,x,run,LifecycleCostLearning.direct,trial,generativeModel,
      forwardModel,LifecycleTurnModel.transition,LifecycleTurnModel.likelihood,adapterLikelihood,LifecycleTurnModel.initial,hb]
  have e : Smoothing.evidence L B q id 1 = (r.mass .low : ℝ) * evidenceMass c v * w.mass k := by
    rw [← Smoothing.fwd_bwd_evidence L B q id 1 0,states]
    simp [a,LifecycleTurnModel.initial,evidenceMass]
    ring
  have hr' : 0 < (r.mass .low : ℝ) := by exact_mod_cast hr
  have hk' : 0 < (w.mass k : ℝ) := by exact_mod_cast hk
  have pos := possible c v
  change (if Smoothing.evidence L B q id 1 = 0 then 0 else
    Smoothing.smoothed L B q id 0 1 (t,.notProbed)) = _
  rw [if_neg (by rw [e]; positivity), Smoothing.smoothed,zero_add,a,e]
  have u : (estimate c.start v : ℝ) =
      instrumentLikelihood provisional.instrument .holds v * c.start / evidenceMass c v :=
    LifecycleClick.marginal _ _
  cases t <;> simp only [reading,u,LifecycleTurnModel.initial]
  · field_simp
  · field_simp
    unfold evidenceMass
    ring

theorem estimated (hr : 0 < r.mass .low) (hk : 0 < w.mass k) (t : ClaimTruth) :
    let x := run c w r
    x.softStateEstimateUpTo x.gen.model.A x.gen.model.A_nonneg (pointStream (observations k v))
      x.betaPrior 1 0 (t,.notProbed) = reading c.start v t := by
  dsimp only
  rw [Trial.softStateEstimateUpTo,Finset.sum_eq_single attemptPolicy]
  · rw [posterior c w r k v hr hk,if_pos rfl,one_mul,smoothed c w r k v hr hk]
  · intro p _ h
    rw [posterior c w r k v hr hk,if_neg h,zero_mul]
  · simp

/-- The two supported coordinates of d use the actual learning
rule, regardless of the other counts or the rate for a, b, c and e.
A strictly positive full table would have other coordinates too. -/
theorem learned (hr : 0 < r.mass .low) (hk : 0 < w.mass k)
    (old : Concentrations SliceState SliceObservation SliceAction 1)
    (h : ∀ t, old.d (t,.notProbed) = c.vector t) (η : ℝ) (hη : 0 ≤ η)
    (ℓ : ℕ → SliceObservation → ℝ) (hl : ∀ i o, 0 ≤ ℓ i o) (t : ClaimTruth) :
    let x := run c w r
    (old.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg
      (pointStream (observations k v)) ℓ hl x.betaPrior 1).d (t,.notProbed) =
      (add c v).vector t := by
  dsimp only
  rw [learning]
  change old.d (t,.notProbed) + _ = c.vector t + _
  rw [h,estimated c w r k v hr hk]

end Smoothed

section Wait
open DarkTower.AIF.Carriers CascadeEFE
open LifecyclePreferenceLearning (lower strength total hole)
local instance : Nonempty SliceObservation := ⟨(none,.low)⟩
def idle : SliceObservation := (none,.low)
/-- The earlier unguarded preference, used for the comparison below. -/
def waited := hole (LifecyclePreferenceLearning.add lower idle)
def rise := Real.log ((strength + 1) / strength)
def reward := Real.log ((lower.conc idle () + 1) / lower.conc idle ())

set_option maxHeartbeats 500000 in
/-- The guarded book records the wait. The next comparison keeps the
starting preference. -/
theorem waitReadout :
    let book := LifecyclePreferenceTable.observe LifecyclePreferenceTable.initial
      (some ⟨"wait",.stop,.whole .low⟩) false true (some idle)
    (LifecyclePreferenceTable.project LifecycleCostLearning.seed book).preference = provisional.preference := by
  dsimp only
  have h := (LifecyclePreferenceTable.waitsOnly
    [some ⟨"wait",.stop,.whole .low⟩] LifecycleCostLearning.seed).2.2.2
  change LifecyclePreferenceTable.project LifecycleCostLearning.seed
    (LifecyclePreferenceTable.observe LifecyclePreferenceTable.initial
      (some ⟨"wait",.stop,.whole .low⟩) false true (some idle)) = _ at h
  rw [h]
  rfl

theorem waitPrice (q : ProbabilityKernel Unit SliceObservation)
    (u : NormalizedAtOne waited) (v : NormalizedAtOne provisional.preference) :
    pragmaticCost q (preferenceKernel waited u) =
      pragmaticCost q (preferenceKernel provisional.preference v) +
      rise - q.mass () idle * reward := by
  let f := q.mass ()
  have changeAt (o : SliceObservation) :
      f o * Real.log (LifecyclePreferenceLearning.mass (LifecyclePreferenceLearning.add lower idle) o) =
      f o * Real.log (LifecyclePreferenceLearning.mass lower o) - f o * rise +
        (if o = idle then f o * reward else 0) := by
    have d := LifecyclePreferenceLearning.Example.shifted lower idle o 1 (by norm_num : (0:ℝ) < 1)
    rw [show LifecyclePreferenceLearning.times lower idle 1 =
      LifecyclePreferenceLearning.add lower idle from rfl,
      Real.log_div one_ne_zero (LifecyclePreferenceLearning.positive _ _).ne',
      Real.log_div one_ne_zero (LifecyclePreferenceLearning.positive _ _).ne',
      Real.log_one,LifecyclePreferenceLearning.lowerStart.1] at d
    unfold rise reward
    by_cases h : o = idle
    · subst o
      simp only [if_true] at d ⊢
      linarith [congrArg (fun x => f idle * x) d]
    · simp only [if_neg h] at d ⊢
      linarith [congrArg (fun x => f o * x) d]
  have z (x y : ℝ) : (if x = 0 then 0 else x * y) = x * y := by split <;> simp_all
  have original : provisional.preference.mass 1 = LifecyclePreferenceLearning.mass lower := by
    rw [← LifecyclePreferenceLearning.lowerStart.2]; rfl
  simp only [pragmaticCost,preferenceKernel,finiteKernel,waited,hole,original,z,
    show q.mass () = f from rfl]
  simp only [changeAt,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    show ∑ o, f o = 1 from kernel_sum _ _,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

open LifecycleCostLearning (score forecast direct)

theorem waitScores (tab : LifecycleCostLearning.Counts) (b : ℚ) :
    score tab .attemptFill b .attempt waited = score tab .attemptFill b .attempt + (rise : EReal) ∧
    score tab .stop b .returnToOperator waited = score tab .stop b .returnToOperator +
      ((rise - (forecast tab .stop).mass .low * reward : ℝ) : EReal) := by
  have n : NormalizedAtOne waited := LifecyclePreferenceLearning.normalized _
  have n' : NormalizedAtOne provisional.preference := LifecycleHoleChoice.prefSum
  have ok (p : SliceObservation → ℝ) : SupportsPrediction waited p :=
    fun o _ => (LifecyclePreferenceLearning.positive _ o).ne'
  have ok' (p : SliceObservation → ℝ) : SupportsPrediction provisional.preference p :=
    fun o _ => (LifecycleHoleChoice.prefPos o).ne'
  have back := LifecycleCostLearning.positive tab .stop .low
  have p : returnPrediction provisional.instrument (forecast tab .stop).mass
      (forecast tab .stop).mass (max 0 (min 1 b)) idle =
        ((forecast tab .stop).mass .low : ℝ) := by
    simp [returnPrediction,idle,LifecycleTurnModel.likelihood,adapterLikelihood,states]
    ring
  simp only [score,direct,LifecycleFirstStep.obs,ite_self,if_true,
    show (fun _ : Fin 1 => SliceAction.attempt) = attemptPolicy from rfl,
    show (fun _ : Fin 1 => SliceAction.returnToOperator) = returnPolicy from rfl]
  constructor
  · rw [attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information _ _ _ _ _ _ _ _ _ _ _ _ back n (ok _),
        attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information _ _ _ _ _ _ _ _ _ _ _ _ back n' (ok' _),
        waitPrice _ n n',attempt_push_eq_predictedOutcome _ _ _ _ _ _ _ _ _ _,
        attempt_predictedOutcome,← EReal.coe_add]
    · simp [attemptPrediction,idle,LifecycleTurnModel.likelihood,adapterLikelihood,states]
      simp only [← EReal.coe_add,← EReal.coe_sub,EReal.coe_eq_coe_iff]
      ring
    · exact (forecast tab .stop).sum_one
  · rw [return_expectedFreeEnergy_eq_pragmaticCost _ _ _ _ _ _ _ _ _ _ _ _ back n (ok _),
        return_expectedFreeEnergy_eq_pragmaticCost _ _ _ _ _ _ _ _ _ _ _ _ back n' (ok' _),
        waitPrice _ n n',return_push_eq_predictedOutcome _ _ _ _ _ _ _ _ _ _,
        return_predictedOutcome,← EReal.coe_add]
    · rw [p,EReal.coe_eq_coe_iff,add_sub_assoc]
    · exact (forecast tab .stop).sum_one

theorem waitLoss :
    ¬ LifecycleCostLearning.wins LifecycleCostLearning.seed (1/6) waited := by
  rw [LifecycleCostLearning.wins,(waitScores _ _).1,(waitScores _ _).2,
    LifecycleCostLearning.attemptCost,LifecycleCostLearning.stopCost,
    LifecycleCostLearning.Example.startExtra,LifecycleCostLearning.Example.startExtra,
    show LifecycleCostLearning.fixedDirect (1/6) = LifecycleClick.direct (1/6) from rfl,
    LifecycleClick.attemptScore,show LifecycleCostLearning.fixedDirect provisional.adequacy =
      LifecycleFirstStep.base provisional from LifecycleCostLearning.fixedHalf]
  have s := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at s
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at s
  rw [s,← EReal.coe_add,← EReal.coe_add,← EReal.coe_add,← EReal.coe_add,EReal.coe_lt_coe_iff,
    LifecycleCostLearning.startLaw]
  change ¬ (price (1/6) + Real.log 2 / 42 + rise <
    stopG + Real.log 2 / 42 + (rise - (↑(if CostBucket.low = .low then (81/84:ℚ) else 1/84) : ℝ) * reward))
  have h : Real.log 2 < reward := by
    unfold reward
    apply Real.log_lt_log (by norm_num)
    norm_num [lower,LifecyclePreferenceLearning.start,strength,idle,
      LifecycleHoleChoice.pref_eq,LifecycleHoleAttemptModel.provisionalPreference]
  norm_num
  linarith [prices.2.2.1,Real.log_two_gt_d9]

end Wait

section Example

/-- Two otherwise equal offers, with the same current costs and
preference. Compare the attempt scores on their own scale. -/
theorem better {x y : ℚ} (lo : 0 ≤ x) (lt : x < y) (hi : y ≤ 1/2) :
    price y < price x := by
  let a := LifecycleClick.attemptChance x
  let b := LifecycleClick.attemptChance y
  have h : 0 < a ∧ a < b ∧ b ≤ 1/2 := by
    have l : (0:ℝ) ≤ x := by exact_mod_cast lo
    have m : (x:ℝ) < y := by exact_mod_cast lt
    have u : (y:ℝ) ≤ 1/2 := by simpa using (show (y:ℝ) ≤ ((1/2:ℚ):ℝ) by exact_mod_cast hi)
    simp only [a,b,LifecycleClick.attemptChance,passing,LifecycleClick.clampBelief,
      min_eq_right (show x ≤ 1 by linarith),min_eq_right (show y ≤ 1 by linarith),
      max_eq_right lo,max_eq_right (show 0 ≤ y by linarith)]
    constructor
    · linarith
    · constructor <;> linarith
  have tangent (u v k : ℝ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
      u * (Real.log (v*k) - Real.log (u*k)) ≤ v - u := by
    have d := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at d
    rw [Real.log_mul hv.ne' hk.ne', Real.log_mul hu.ne' hk.ne',add_sub_add_right_eq_sub]
    simpa [mul_sub,mul_div_cancel₀ _ hu.ne'] using mul_le_mul_of_nonneg_left d hu.le
  obtain ⟨al,ab,bh⟩ := h
  have m := tangent a b (33/8) (by linarith) (by linarith) (by norm_num)
  have n := tangent (1-a) (1-b) 33 (by linarith) (by linarith) (by norm_num)
  have r := Real.log_lt_log (show 0 < b*(33/8) by linarith) (show b*(33/8) < (1-b)*33 by linarith)
  change b * _ + (1-b) * _ - _ < a * _ + (1-a) * _ - _
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr r)]

theorem ordered (x y : ℚ) :
    LifecycleCostLearning.score LifecycleCostLearning.seed .attemptFill x .attempt <
    LifecycleCostLearning.score LifecycleCostLearning.seed .attemptFill y .attempt ↔
    price x < price y := by
  rw [LifecycleCostLearning.attemptCost,LifecycleCostLearning.attemptCost,
    lt_iff_not_ge,LifecycleCostLearning.shiftOrder,← lt_iff_not_ge]
  change (LifecycleClick.direct x).expectedFreeEnergy _ _ _ <
    (LifecycleClick.direct y).expectedFreeEnergy _ _ _ ↔ _
  rw [LifecycleClick.attemptScore,LifecycleClick.attemptScore,EReal.coe_lt_coe_iff]
  rfl

theorem switches :
    let old := estimate (3/4) .recordedMismatch
    let fresh := ((List.replicate 28 ObservationValue.recordedMismatch).foldl add seed).start
    let score := fun b => LifecycleCostLearning.score LifecycleCostLearning.seed .attemptFill b .attempt
    old = 1/4 ∧ fresh = 1/5 ∧ score seed.start < score old ∧ score old < score fresh ∧
    LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) fresh := by
  dsimp only
  have fresh : (missSequence 28).start = 1/5 := by decide +kernel
  rw [actualPrefix 28,fresh,initialValue.2.2,
    show estimate (3/4) .recordedMismatch = 1/4 by rw [miss]; norm_num]
  exact ⟨rfl,rfl,(ordered _ _).mpr (better (by norm_num) (by norm_num) (by norm_num)),
    (ordered _ _).mpr (better (by norm_num) (by norm_num) (by norm_num)),
    fresh ▸ guard (missSequence 28)⟩

/-- The two prices on a supplied table. Its first row already has
the updated belief. Its second row is the fresh offer. -/
def offers : SavedOn (Fin 3) :=
  let s := SituatedHandOver.Example.twoFailed
  let old := SituatedHandOver.Example.typedRow (estimate (3/4) .recordedMismatch)
  let new := { SituatedHandOver.Example.another with belief := none }
  {s with mission := {s.mission with rows := [old,new]}}

theorem offerOrder :
    let c := (List.replicate 28 ObservationValue.recordedMismatch).foldl add seed
    let score := fun d i =>
      LifecycleCostLearning.score LifecycleCostLearning.seed .attemptFill
        (prior d offers i) .attempt
    score seed "another" < score seed "other" ∧ score c "other" < score c "another" := by
  dsimp only
  have before (d : Counts) : prior d offers "other" = estimate (3/4) .recordedMismatch := by
    apply keeps
    rfl
  have new (d : Counts) : prior d offers "another" = d.start := by
    apply fresh
    rfl
  rw [before, new, before, new]
  exact ⟨switches.2.2.1,switches.2.2.2.1⟩

end Example
end
end DarkTower.WarMachine.LifecycleStartLearning
