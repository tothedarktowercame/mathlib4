import DarkTower.WarMachine.LifecycleHoleSoftStop
import DarkTower.WarMachine.LifecycleHoleNoVerdict

/-!
Positive columns carry a rate-one update on the enacted unit alone.
A zero stop or empty final reading leaves them unchanged. The builder
holds the first belief q fixed across slots; installation replaces E.
No belief is carried, and no plan message or joined run is constructed.
-/
namespace DarkTower.WarMachine.LifecycleHoleDispatchCarry
open DarkTower.AIF PolicyPrecision LifecycleHoleCellNovelty
open LifecycleHoleFamilyRun (SoftLowerRun)
open LifecycleHoleChoice (O U high low equal)
open LifecycleHoleNovelty (A B pass updated)
open LifecycleHoleAscent (point)
open LifecycleHoleAscentNothing (stream)
open LifecycleHoleProductHand.Fixture (seed)
noncomputable section

abbrev D := {a : U → O → ℝ // ∀ u o, 0 < a u o}
def build (q : Belief O) (E : LifecycleHoleCandidates.Handed LifecycleHoleCandidates.Examples.Index)
    (β : PolicyTemperature) (d : D) := learnTrial d.1 d.2 q E β

variable {x : Trial (U × O) O U 1} {test : (U × O → ℝ) → Prop}
  (d : D) (r : SoftLowerRun x test)
def succ : D :=
  if h : 0 < r.halt.stop then
    ⟨fun v z => d.1 v z + if v = (r.halt.turn 0 h).action then r.ξ 1 z else 0,
      fun v z => add_pos_of_pos_of_nonneg (d.2 v z) (ite_nonneg (r.nonneg 1 z) le_rfl)⟩
  else d

theorem stopped (h : r.halt.stop = 0) : succ d r = d := by simp [succ, h]
theorem empty (h : r.ξ 1 = fun _ => 0) : succ d r = d := by
  apply Subtype.ext
  unfold succ
  split <;> simp [h]

variable (h : 0 < r.halt.stop) {u : U} (hu : (r.halt.turn 0 h).action = u)
  {o : O} (ho : r.ξ 1 = point o)
include hu ho
theorem entry (v : U) (z : O) :
    (succ d r).1 v z = d.1 v z + if z = o ∧ v = u then 1 else 0 := by
  simp only [succ, dif_pos h, hu, ho, point, ite_and]
  split_ifs <;> rfl

theorem total (v : U) :
    ∑ z, (succ d r).1 v z = (∑ z, d.1 v z) + if v = u then 1 else 0 := by
  simp [entry d r h hu ho, Finset.sum_add_distrib, ite_and]

def table (c : Concentrations U O U 1) : D := ⟨fun v z => c.a.conc z v, fun v z => c.a.pos z v⟩
theorem noVerdict (k : LifecycleTurn.CostBucket) (hk : o = (none, k)) (v : U) (z : O) :
    (succ (table seed) r).1 v z = (LifecycleHoleNoVerdict.learned high low u k).a.conc z v := by
  rw [entry _ r h hu ho, hk, LifecycleHoleNoVerdict.increment]; rfl

theorem enactedReturn (hk : o.1 = none) (hr : u = none) :
    (succ d r).1 none (none, o.2) = d.1 none (none, o.2) + 1 := by
  rw [entry d r h hu ho, hr]; simp [Prod.ext_iff, hk]

theorem a4Pass (hp : o = pass) (ha : u = A) :
    succ (table seed) r = table (updated seed) := by
  apply Subtype.ext
  funext v z
  rw [entry _ r h hu ho, hp, ha]
  simp [table, updated, DirichletLearning.step, ite_and]
  split_ifs <;> rfl

variable (β : PolicyTemperature)
def value (b : D) (v : U) :=
  let t := build (LifecycleHoleStartRisk.forecast none).predicted equal β b
  t.noveltyStep t.gen.model (fun _ => v) 1

theorem afterPass (hp : o = pass) (ha : u = A) (v : U) :
    value β (succ (table seed) r) v = if v = A then 11/25 else 11/23 := by
  rw [a4Pass r h hu ho hp ha]
  exact (counts (LifecycleHoleStartRisk.forecast none).predicted equal β v).2

omit hu ho in
theorem afterEmpty (he : r.ξ 1 = fun _ => 0) (v : U) :
    value β (succ (table seed) r) v = 11/23 := by
  rw [empty _ r he]
  exact (counts (LifecycleHoleStartRisk.forecast none).predicted equal β v).1

include h in
omit hu ho in
theorem changes (c : Concentrations (U × O) O U 1) (h0 : r.ξ 0 = fun _ => 0)
    (s : U × O) (z : O) :
    (LifecycleHoleFamilyRun.learn 1 zero_le_one c r).a.conc z s =
      c.a.conc z s + r.ξ 1 z * r.halt.lastEstimate s := by
  have hs : r.halt.stop = 1 := by have := r.halt.stop_le; omega
  unfold LifecycleHoleFamilyRun.learn
  rw [hs]
  simp [Concentrations.learnSoftUpTo, DirichletLearning.accumulate_conc, Trial.softPairsUpTo,
    List.ofFn_succ, h0, Trial.StoppedReading.lastEstimate, hs]

open LifecycleHoleSoftStop (one)
open LifecycleHoleAscentSupport renaming pass → mediumPass
def checked (o : O) :=
  one (table seed).1 (table seed).2 (LifecycleHoleStartRisk.forecast none).predicted equal β
    (stream o) rfl ⟨fun _ => A, by change (0 : ℝ) < 1; norm_num⟩
    (by intro n z; unfold stream; split <;> simp only [le_refl]; exact ite_nonneg zero_le_one le_rfl)

omit hu ho in
theorem control (c : Concentrations (U × O) O U 1) :
    let run := checked β mediumPass
    let l := LifecycleHoleFamilyRun.learn 1 zero_le_one c run
    let δ := fun v => l.a.conc mediumPass (v, mediumPass) - c.a.conc mediumPass (v, mediumPass)
    (δ A, δ B, δ none) = (16/23, 6/23, 1/23) ∧
      let i := (run.halt.turn 0 Nat.one_pos).action; ∀ v, (succ (table seed) run).1 v mediumPass =
        (table seed).1 v mediumPass + if v = i then 1 else 0 := by
  let run := checked β mediumPass
  have delta (v : U) : (LifecycleHoleFamilyRun.learn 1 zero_le_one c run).a.conc mediumPass (v, mediumPass) -
      c.a.conc mediumPass (v, mediumPass) = LifecycleHoleCellNoveltyAscent.post
        (table seed).1 (table seed).2 (LifecycleHoleStartRisk.forecast none).predicted equal β mediumPass (fun _ => v) := by
    rw [changes run Nat.one_pos c rfl, add_sub_cancel_left]
    change point mediumPass mediumPass * LifecycleHoleCellNoveltyAscent.estimate _ _ _ _ _ _ _ = _
    rw [LifecycleHoleCellNoveltyAscent.joint]; simp [point]
  refine ⟨?_, fun v => ?_⟩
  · dsimp only
    rw [delta, delta, delta]
    obtain ⟨i,j,k⟩ := LifecycleHoleCellNoveltyAscent.numbers β
    exact Prod.ext i (Prod.ext j k)
  · rw [entry _ run Nat.one_pos rfl (o := mediumPass) rfl]; simp; rfl

open LifecycleHoleProductHand.Fixture
open LifecycleHoleFamilyRun (install)
omit hu ho in
theorem slot (i : U) (ξ : ℕ → O → ℝ) (h0 : ξ 0 = fun _ => 0) (hn : ∀ n z, 0 ≤ ξ n z) :
    ∃ run : SoftLowerRun (install join (single i) (base β) prediction nonneg sum) (fun _ => False),
      run.ξ = ξ ∧ run.halt.stop = 1 ∧ ∃ ht : 0 < run.halt.stop, (run.halt.turn 0 ht).action = i := by
  let H := (single i).descend prediction nonneg
  let P := fun (t : Trial (U × O) O U 1) => ∃ run : SoftLowerRun t (fun _ => False), run.ξ = ξ ∧ run.halt.stop = 1 ∧
    ∃ ht : 0 < run.halt.stop, (run.halt.turn 0 ht).action = i
  change P (install join (single i) (base β) prediction nonneg sum)
  unfold base; rw [LifecycleHoleProductHand.trialEquality]
  have support (p) : (learnTrial (fun i z => seed.a.conc z i) (fun i z => seed.a.pos z i) (LifecycleHoleStartRisk.forecast none).predicted
      (LifecycleHoleStartHand.asHanded H) β).gen.E.weight p = if p 0 = i then 1 else 0 := by
    rw [LifecycleHoleProductHand.reindexed]; exact weight β i prediction nonneg sum p
  refine ⟨one _ _ _ _ _ ξ h0 ⟨fun _ => i, by rw [support]; simp⟩ hn, rfl, rfl, Nat.one_pos, ?_⟩
  apply LifecycleHoleSoftStop.action
  intro p hp; rw [support] at hp; by_contra ne; simp [ne] at hp

omit hu ho in
theorem fixture (i : U) (hi : i = A ∨ i = none) :
    ∃ run : SoftLowerRun (install join (single i) (base β) prediction nonneg sum) (fun _ => False),
      run.halt.stop = 1 ∧ ∀ v, value β (succ (table seed) run) v = if i = A ∧ v = A then 11/25 else 11/23 := by
  rcases hi with rfl|rfl
  · obtain ⟨r, hr, hs, h, ha⟩ := slot β A (stream pass) rfl (checked β pass).nonneg
    exact ⟨r, hs, fun v => by simpa using afterPass r h ha (by rw [hr]; rfl) β rfl rfl v⟩
  · obtain ⟨r, hr, hs, _⟩ := slot β none (fun _ _ => 0) rfl (fun _ _ => le_rfl)
    exact ⟨r, hs, fun v => by simpa [A] using afterEmpty r β (by rw [hr]) v⟩
