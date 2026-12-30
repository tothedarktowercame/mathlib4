import DarkTower.WarMachine.SelectionRankEvidence
import DarkTower.WarMachine.SelectionDraw
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex

/-!
Compare action masses among picks strictly better than stopping. Equal picks
with equal compiled policies are one alternative, represented by their best
member's mass. Only a tie between distinct alternatives uses a sealed draw.
Missing or refused rows and an empty menu on a nonempty field refuse.
Q11's text, the budget, the explanation, field order and field reading are open.
-/
namespace DarkTower.WarMachine.SelectionDecision
open SelectionCascadeTrial SelectionGOverCascades SelectionDraw
open DarkTower.AIF PolicyPrecision
noncomputable section
open scoped Classical
abbrev Alternative := WithBot R20Step.Target ×ₗ List ℕ
structure Keying {n : ℕ} {B : Type} (m : Menu n B) where
  code : SelectionPolicy → List ℕ
  faithful : ∀ i j, pick m i = pick m j → code (m.policies i) = code (m.policies j) →
    m.policies i = m.policies j

inductive Refusal (n : ℕ) where
  | emptyMenu
  | missing (i : Fin n)
  | refused (i : Fin n) (d : CascadeCoApplyG.Refusal)
  | draw

inductive Outcome (n : ℕ) where
  | abstainEmptyField
  | stopEpoch
  | chosen (a : Alternative) (indices : Finset (Fin n)) (tied : Finset Alternative) (used : Option Draw)
variable {n : ℕ} {B : Type} (m : Menu n B) (k : Keying m)
def key (i : Fin n) : Alternative := toLex ((pick m i : WithBot R20Step.Target), k.code (m.policies i))
def group (a : Alternative) := Finset.univ.filter fun i => key m k i = a
theorem members (i j : Fin n) : j ∈ group m k (key m k i) ↔
    pick m j = pick m i ∧ m.policies j = m.policies i := by
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and, key, toLex_inj, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, k.faithful _ _ h.1 h.2⟩, fun h => ⟨h.1, congrArg k.code h.2⟩⟩
def eligible (stopG : ℝ) (i : Fin n) := (pick m i).isSome ∧ ∃ g, score m i = some (.ok g) ∧ g < stopG
variable [NeZero n] (h : Admitted m) (E : Habit (Policy (Fin n) 1)) (β : PolicyTemperature) (stopG : ℝ)
def best (i : Fin n) := eligible m stopG i ∧
  ∀ j, eligible m stopG j → mass m h E β j ≤ mass m h E β i
def tied := (Finset.univ.filter (best m h E β stopG)).image (key m k)
def drawAt (s : Finset Alternative) (d : Option Draw) : Option (Alternative × Option Draw) :=
  if s.card = 1 then s.sort.head?.map (·, none)
  else d.bind fun u => if u.Valid then s.sort[⌊u.u * s.card⌋₊]?.map (·, some u) else none
def decide (d : Option Draw) : Except (Refusal n) (Outcome n) :=
  if m.field = [] then .ok .abstainEmptyField
  else if ¬ ∃ i, eligible m stopG i then .ok .stopEpoch
  else match drawAt (tied m k h E β stopG) d with
    | none => .error .draw
    | some (a, u) => .ok (.chosen a (group m k a) (tied m k h E β stopG) u)
theorem drawSound {s : Finset Alternative} {d : Option Draw} {a : Alternative} {u : Option Draw}
    (hd : drawAt s d = some (a,u)) : a ∈ s ∧ (s.card = 1 → u = none) := by
  unfold drawAt at hd
  split at hd
  · obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp hd; cases eq
    exact ⟨Finset.mem_sort _ |>.mp (List.mem_of_head? hx), fun _ => rfl⟩
  · rename_i hn
    obtain ⟨w, _, hw⟩ := Option.bind_eq_some_iff.mp hd
    split at hw
    · obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp hw; cases eq
      exact ⟨Finset.mem_sort _ |>.mp (List.mem_of_getElem? hx), fun h => (hn h).elim⟩
    · cases hw
theorem sound {d : Option Draw} {a : Alternative} {is : Finset (Fin n)} {s : Finset Alternative}
    {u : Option Draw} (hd : decide m k h E β stopG d = .ok (.chosen a is s u)) :
    s = tied m k h E β stopG ∧ is = group m k a ∧ (s.card = 1 → u = none) ∧
    ∃ i ∈ is, key m k i = a ∧ best m h E β stopG i ∧
      ∀ j ∈ is, pick m j = (ofLex a).1 ∧ eligible m stopG j := by
  unfold decide at hd
  split at hd <;> [cases hd; skip]
  split at hd <;> [cases hd; skip]
  split at hd <;> [cases hd; skip]
  rename_i a' u' he; cases hd
  obtain ⟨ha, hu⟩ := drawSound he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have bi := (Finset.mem_filter.mp hi).2
  refine ⟨rfl, rfl, hu, i, (members _ _ _ _).mpr ⟨rfl,rfl⟩, rfl, bi, ?_⟩
  intro j hj
  obtain ⟨hp, heq⟩ := (members _ _ _ _).mp hj
  refine ⟨hp, ?_⟩
  unfold eligible score row
  rw [hp, heq]
  exact bi.1
def relabel (e : Fin n ≃ Fin n) : Outcome n → Outcome n
  | .chosen a is s u => .chosen a (is.image e) s u
  | o => o
theorem orderFree {m' : Menu n B} (k' : Keying m') (h' : Admitted m')
    (E' : Habit (Policy (Fin n) 1)) (e : Fin n ≃ Fin n)
    (field : m'.field = m.field) (keys : ∀ i, key m' k' (e i) = key m k i)
    (good : ∀ i, eligible m' stopG (e i) ↔ eligible m stopG i)
    (masses : ∀ i, mass m' h' E' β (e i) = mass m h E β i) (d : Option Draw) :
    decide m' k' h' E' β stopG d = (decide m k h E β stopG d).map (relabel e) := by
  have eq : ∀ i, best m' h' E' β stopG (e i) ↔ best m h E β stopG i := by
    intro i; unfold best; rw [good, e.symm.forall_congr_left]
    simp only [Equiv.symm_symm, good, masses]
  have ht : tied m' k' h' E' β stopG = tied m k h E β stopG := by
    ext a
    simp only [tied, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e.symm.exists_congr_left]; simp only [Equiv.symm_symm, eq, keys]
  have hg (a) : group m' k' a = (group m k a).image e := by
    ext i; obtain ⟨j,rfl⟩ := e.surjective i
    simp [group, keys, e.injective.eq_iff]
  have he : (∃ i, eligible m' stopG i) ↔ ∃ i, eligible m stopG i := by
    rw [e.symm.exists_congr_left]; simp only [Equiv.symm_symm, good]
  unfold decide; simp only [field, he, ht]
  split <;> [rfl; skip]
  split <;> [rfl; skip]
  split
  · rfl
  · simp only [hg]; rfl
def fault (i : Fin n) : Option (Refusal n) :=
  match score m i with
  | none => some (.missing i)
  | some (.error d) => some (.refused i d)
  | some (.ok _) => none
def run (E : Habit (Policy (Fin n) 1)) (β : PolicyTemperature) (stopG : ℝ) (d : Option Draw) :
    Except (Refusal n) (Outcome n) :=
  if hn : n = 0 then if m.field = [] then .ok .abstainEmptyField else .error .emptyMenu
  else if h : Admitted m then
    letI : NeZero n := ⟨hn⟩
    decide m k h E β stopG d
  else
    let bad := Finset.univ.filter fun i => (fault m i).isSome
    have hb : bad.Nonempty := by
      by_contra he
      apply h
      intro i
      have hi : ¬ (fault m i).isSome := fun hf => he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
      cases hi' : score m i with
      | none => simp [fault, hi'] at hi
      | some z => cases z with
        | error e => simp [fault, hi'] at hi
        | ok g => exact ⟨g, rfl⟩
    .error ((fault m (bad.min' hb)).get (Finset.mem_filter.mp (bad.min'_mem hb)).2)
theorem empty (m : Menu 0 B) (k : Keying m) (E : Habit (Policy (Fin 0) 1))
    (β : PolicyTemperature) (s : ℝ) (d : Option Draw) :
    run m k E β s d = if m.field = [] then .ok .abstainEmptyField else .error .emptyMenu := by
  rw [run, dif_pos rfl]
def tag : SelectionPattern → ℕ
  | .onlyWhatCanStartNow => 0 | .prepareTheGround => 1 | .whatOthersWaitOnFirst => 2
  | .findOutBeforeBuilding => 3 | .servesAWay => 4
def code (p : SelectionPolicy) := p.patterns.map tag

namespace Example
open SelectionCascadeTrial.Example (R)
open SelectionBenefitScore (policy)
open SelectionCascadeScores.Example (extra)
open SelectionPolicyConstruction.Example (built policies idx cs count accepted value rows)
open SelectionRankEvidence.Example (rankedMenu valid scores)
abbrev one := SelectionCascadeTrial.Example.menu
theorem onePick (i : Fin 3) : pick one i = if i = 1 then some 2 else some 1 := by
  fin_cases i <;> rfl
def k1 : Keying one := ⟨code, by
  intro i j; rw [onePick, onePick]
  fin_cases i <;> fin_cases j <;> simp [one, SelectionCascadeTrial.Example.menu, code, policy, extra, tag]⟩
def k2 : Keying built := ⟨code, by
  intro i j _; rw [policies, policies]; split <;> split <;> simp [code, tag, extra, policy]⟩
def two := rankedMenu (fun _ => false)
theorem twoPick (i : Fin 2) : pick two i = some (i.val + 1) := by
  fin_cases i
  · exact SelectionRankEvidence.Example.rankRead.1
  · exact SelectionRankEvidence.Example.rankRead.2.2.1
def k3 : Keying two := ⟨code, by
  intro i j hp _; rw [twoPick, twoPick] at hp; exact congrArg two.policies (Fin.ext (by simpa using hp))⟩
variable (β : PolicyTemperature)
local instance : NeZero cs.length := ⟨by rw [count]; decide⟩
def upper := R (1/7)
theorem unique {m : Menu n B} (k : Keying m) (h : Admitted m)
    (ne : m.field ≠ []) (i : Fin n) (hw : eligible m upper i)
    (le : ∀ j, mass m h (Habit.uniform _) β j ≤ mass m h (Habit.uniform _) β i)
    (lt : ∀ j, key m k j ≠ key m k i →
      mass m h (Habit.uniform _) β j < mass m h (Habit.uniform _) β i) (d : Option Draw) :
    decide m k h (Habit.uniform _) β upper d =
      .ok (.chosen (key m k i) (group m k (key m k i)) {key m k i} none) := by
  have ht : tied m k h (Habit.uniform _) β upper = {key m k i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, ?_⟩, rfl⟩
      exact fun j _ => le j
    · intro a ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha; by_contra e
      exact (lt j e).not_ge ((Finset.mem_filter.mp hj).2.2 i hw)
  simp [decide, ne, show ∃ i, eligible m upper i from ⟨i, hw⟩, ht, drawAt]
theorem oneWins (d : Option Draw) :
    decide one k1 SelectionCascadeTrial.Example.admitted (Habit.uniform _) β upper d =
      .ok (.chosen (key one k1 1) {1} {key one k1 1} none) := by
  let h := SelectionCascadeTrial.Example.admitted
  have hw : eligible one upper 1 := ⟨by rw [onePick]; decide, _, SelectionCascadeTrial.Example.ok3 1,
    by change R (11/12) - 1/4 < R (1/7); linarith [SelectionRankEvidence.Example.comparison]⟩
  have lt : ∀ j, j ≠ 1 → mass one h (Habit.uniform _) β j < mass one h (Habit.uniform _) β 1 := by
    intro j hj
    apply massLt _ _ _ _ _ SelectionCascadeTrial.Example.ok3 (fun _ => rfl) one_pos
    fin_cases j
    · exact SelectionCascadeTrial.Example.order.1.trans SelectionCascadeTrial.Example.order.2
    · exact False.elim (hj rfl)
    · exact SelectionCascadeTrial.Example.order.1
  have hg : group one k1 (key one k1 1) = {1} := by
    ext j; rw [members, onePick, onePick]; fin_cases j <;> simp
  rw [← hg]
  apply unique β k1 h (by decide) 1 hw
  · intro j; by_cases eq : j = 1
    · rw [eq]
    · exact (lt j eq).le
  · exact fun j hne => lt j (fun eq => hne (congrArg _ eq))
theorem twinsWin (d : Option Draw) :
    decide built k2 accepted (Habit.uniform _) β upper d =
      .ok (.chosen (key built k2 (idx 1)) {idx 1, idx 2} {key built k2 (idx 1)} none) := by
  have hw : eligible built upper (idx 1) := ⟨by simp [pick, rows], _, congrArg Prod.snd (rows _),
    by change R (1/7) - 1/2 < R (1/7); linarith⟩
  have ok : ∀ i, score built i = some (.ok (value i)) := fun i => congrArg Prod.snd (rows _)
  have lt (j) (hj : j.val = 0) : mass built accepted (Habit.uniform _) β j <
      mass built accepted (Habit.uniform _) β (idx 1) := by
    apply massLt _ _ _ _ _ ok (fun _ => rfl) one_pos
    simp [value, idx, hj]
    linarith
  have hg : group built k2 (key built k2 (idx 1)) = {idx 1, idx 2} := by
    ext j; rw [members, pick, pick, rows, rows, policies, policies]
    have hj : j.val < 3 := by simpa only [count] using (show j.val < cs.length from j.isLt)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx, true_and]
    split <;> simp [extra, policy] <;> omega
  rw [← hg]
  apply unique β k2 accepted (by decide) (idx 1) hw
  · intro j; by_cases hj : j.val = 0
    · exact (lt j hj).le
    · rw [taskMass _ _ _ _ _ ok, taskMass _ _ _ _ _ ok]
      simp [extendedPolicyPosterior, extendedPolicyWeight, Habit.uniform, value, idx, hj]
  · intro j hn; apply lt j
    by_contra hj; apply hn
    simp [key, k2, pick, rows, policies, idx, hj]
def reverse : Menu 2 Bool := { two with policies := fun i => two.policies (1 - i) }
def kr : Keying reverse := ⟨code, by
  intro i j hp hc
  exact k3.faithful (1-i) (1-j) hp hc⟩
def vr : Admitted reverse := fun i => valid (fun _ => false) (1-i)
theorem tie {m : Menu 2 Bool} (k : Keying m) (h : Admitted m)
    (hs : ∀ i, score m i = some (.ok (R (1/7) - 1/4))) (hp : ∀ i, (pick m i).isSome) :
    tied m k h (Habit.uniform _) β upper = {key m k 0, key m k 1} := by
  have eq (i j) : mass m h (Habit.uniform _) β i = mass m h (Habit.uniform _) β j := by
    rw [taskMass _ _ _ _ _ hs, taskMass _ _ _ _ _ hs]; rfl
  have all : Finset.univ.filter (best m h (Habit.uniform _) β upper) = Finset.univ := by
    ext i
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hp i, _, hs i,
      sub_lt_self _ (by norm_num)⟩, fun j _ => (eq j i).le⟩) (Finset.mem_univ _)
  rw [tied, all, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]; simp
def a : Alternative := toLex (some 1, [0])
def b : Alternative := toLex (some 2, [0])
theorem twoTie : tied two k3 (valid (fun _ => false)) (Habit.uniform _) β upper = {a, b} := by
  rw [tie β k3 _ (fun i => scores (fun _ => false) i) (fun i => by rw [twoPick]; rfl)]
  exact rfl
theorem revTie : tied reverse kr vr (Habit.uniform _) β upper = {a, b} := by
  rw [tie β kr vr (fun i => scores (fun _ => false) (1-i)) (fun i => by
    change (pick two (1-i)).isSome; rw [twoPick]; rfl)]
  exact Finset.pair_comm _ _
theorem draws : drawAt {a,b} (some ⟨0⟩) = some (a, some ⟨0⟩) ∧
    drawAt {a,b} (some ⟨1/2⟩) = some (b, some ⟨1/2⟩) := by
  have ne : a ≠ b := by decide
  have sorted : ({a,b} : Finset Alternative).sort = [a,b] := by
    rw [Finset.sort_insert _ (by simp; decide) (by simp [ne]), Finset.sort_singleton]
  norm_num [drawAt, Finset.card_pair ne, sorted, Draw.Valid]

theorem picked (d : Option Draw) (v : Alternative) (hd : drawAt {a,b} d = some (v,d)) :
    decide two k3 (valid (fun _ => false)) (Habit.uniform _) β upper d =
      .ok (.chosen v (group two k3 v) {a,b} d) ∧
    decide reverse kr vr (Habit.uniform _) β upper d =
      .ok (.chosen v (group reverse kr v) {a,b} d) := by
  have h : eligible two upper 0 := ⟨by rw [twoPick]; rfl, _, scores (fun _ => false) 0,
    sub_lt_self _ (by norm_num)⟩
  have hr : eligible reverse upper 1 := h
  constructor
  · simp [decide, show two.field ≠ [] by decide, show ∃ i, eligible two upper i from ⟨0,h⟩, twoTie, hd]
  · simp [decide, show reverse.field ≠ [] by decide, show ∃ i, eligible reverse upper i from ⟨1,hr⟩, revTie, hd]
theorem sealed :
    decide two k3 (valid (fun _ => false)) (Habit.uniform _) β upper (some ⟨0⟩) =
      .ok (.chosen a (group two k3 a) {a,b} (some ⟨0⟩)) ∧
    decide two k3 (valid (fun _ => false)) (Habit.uniform _) β upper (some ⟨1/2⟩) =
      .ok (.chosen b (group two k3 b) {a,b} (some ⟨1/2⟩)) :=
  ⟨(picked β _ _ draws.1).1, (picked β _ _ draws.2).1⟩
theorem stops (d : Option Draw) :
    decide two k3 (valid (fun _ => false)) (Habit.uniform _) β (R (1/7) - 1/4) d = .ok .stopEpoch := by
  have no : ¬ ∃ i, eligible two (R (1/7) - 1/4) i := by
    rintro ⟨i, _, g, hg, lt⟩
    rw [show score two i = some (.ok (R (1/7) - 1/4)) from scores (fun _ => false) i] at hg
    cases hg; exact lt_irrefl _ lt
  rw [decide, if_neg (show two.field ≠ [] by decide), if_pos no]
def absent : Menu 2 Bool := { two with reading := fun b => if b then two.reading b else none }
def ka : Keying absent := ⟨code, k3.faithful⟩
theorem missing (d : Option Draw) :
    run absent ka (Habit.uniform _) β upper d = .error (.missing 0) := by
  have no : ¬ Admitted absent := by
    intro h; obtain ⟨g, hg⟩ := h 0
    change (none : SelectionMissionChoice.Score) = some (.ok g) at hg; cases hg
  rw [run, dif_neg (by decide), dif_neg no]
  have eq : Finset.univ.filter (fun i => (fault absent i).isSome) = {0} := by
    ext i; fin_cases i <;> simp [fault, show score absent 0 = none from rfl,
      show score absent 1 = some (.ok (R (1/7) - 1/4)) from scores (fun _ => false) 1]
  have hi (hb) : (Finset.univ.filter (fun i => (fault absent i).isSome)).min' hb = 0 := by
    have mem := Finset.min'_mem _ hb
    exact Finset.mem_singleton.mp ((Finset.ext_iff.mp eq _).mp mem)
  simp only [hi]
  rfl

end Example
end
end DarkTower.WarMachine.SelectionDecision
