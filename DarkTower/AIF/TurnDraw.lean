import DarkTower.AIF.Turn
import DarkTower.WarMachine.SelectionDraw

/-!
Trial.Selects gives all actions of greatest mass. The provisional S7 rule
uses SelectionDraw's sealed input and the indexing rule of SelectionDecision.drawAt.
The action order comes from the caller. A unique maximum needs no draw.
The result concerns a given temperature and turn.
-/
namespace DarkTower.AIF.TurnDraw
open DarkTower.WarMachine.SelectionDraw (Draw)
open PolicyPrecision
open scoped Classical
noncomputable section

variable {U : Type*} [LinearOrder U]

/-- SelectionDecision.drawAt on any ordered set of alternatives. -/
def drawAt (s : Finset U) (d : Option Draw) : Option (U × Option Draw) :=
  if s.card = 1 then s.sort.head?.map (·, none)
  else d.bind fun u => if u.Valid then s.sort[⌊u.u * s.card⌋₊]?.map (·, some u) else none

theorem member {s : Finset U} {d : Option Draw} {a : U} {u : Option Draw}
    (h : drawAt s d = some (a,u)) : a ∈ s := by
  unfold drawAt at h
  split at h
  · obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact (Finset.mem_sort _).mp (List.mem_of_head? hx)
  · obtain ⟨w,_,hw⟩ := Option.bind_eq_some_iff.mp h
    split at hw
    · obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp hw
      cases eq
      exact (Finset.mem_sort _).mp (List.mem_of_getElem? hx)
    · cases hw

theorem drawTotal {s : Finset U} (hs : s.Nonempty) {d : Draw} (hd : d.Valid) :
    (drawAt s (some d)).isSome := by
  unfold drawAt
  split
  · rename_i h
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
    simp [ha,Finset.sort_singleton]
  · have hi : ⌊d.u * s.card⌋₊ < s.sort.length := by
      rw [Finset.length_sort, Nat.floor_lt (mul_nonneg hd.1 (Nat.cast_nonneg _))]
      exact mul_lt_of_lt_one_left (by exact_mod_cast Finset.card_pos.mpr hs) hd.2
    simp [hd,List.getElem?_eq_getElem hi]

theorem invalid {s : Finset U} (h : s.card ≠ 1) {d : Draw} (hd : ¬ d.Valid) :
    drawAt s (some d) = none := by
  simp [drawAt,h,hd]

variable {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] {T : ℕ} (x : Trial S O U T) (o : ℕ → O)
  (β : PolicyTemperature) (t : ℕ) (ht : t < T)

def tiedActions := Finset.univ.filter (x.Selects o β t ht)

theorem mem_tiedActions (u : U) : u ∈ tiedActions x o β t ht ↔ x.Selects o β t ht u := by
  simp [tiedActions]

theorem nonempty [Nonempty U] : (tiedActions x o β t ht).Nonempty := by
  obtain ⟨u,h⟩ := x.exists_selects o β t ht
  exact ⟨u,(mem_tiedActions _ _ _ _ _ _).mpr h⟩

def choose (d : Option Draw) := drawAt (tiedActions x o β t ht) d

theorem sound {d : Option Draw} {u : U} {used : Option Draw}
    (h : choose x o β t ht d = some (u,used)) : x.Selects o β t ht u :=
  (mem_tiedActions _ _ _ _ _ _).mp (member h)

theorem unique {u : U} (h : x.Selects o β t ht u)
    (only : ∀ a, x.Selects o β t ht a → a = u) (d : Option Draw) :
    choose x o β t ht d = some (u,none) := by
  have eq : tiedActions x o β t ht = {u} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_tiedActions _ _ _ _ _ _).mpr h,
      fun a ha => only a ((mem_tiedActions _ _ _ _ _ _).mp ha)⟩
  simp [choose,eq,drawAt,Finset.sort_singleton]

theorem needsDraw {u v : U} (hu : x.Selects o β t ht u) (hv : x.Selects o β t ht v)
    (ne : u ≠ v) : choose x o β t ht none = none := by
  have h : (tiedActions x o β t ht).card ≠ 1 := by
    intro e
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp e
    have m := (mem_tiedActions _ _ _ _ _ _).mpr hu
    have n := (mem_tiedActions _ _ _ _ _ _).mpr hv
    rw [ha,Finset.mem_singleton] at m n
    exact ne (m.trans n.symm)
  simp [choose,drawAt,h]

theorem total [Nonempty U] {d : Draw} (hd : d.Valid) :
    (choose x o β t ht (some d)).isSome :=
  drawTotal (nonempty x o β t ht) hd

theorem replay {S' O' : Type*} [Fintype S'] [DecidableEq S'] [Fintype O'] [DecidableEq O']
    {T' : ℕ} (y : Trial S' O' U T') (p : ℕ → O') (γ : PolicyTemperature) (k : ℕ) (hk : k < T')
    (h : tiedActions x o β t ht = tiedActions y p γ k hk) (d : Option Draw) :
    choose x o β t ht d = choose y p γ k hk d := congrArg (fun s => drawAt s d) h

namespace Example
open PolicyHorizon PolicyRollout

def model : ForwardModel Unit Unit Bool where
  B := fun _ _ _ => 1
  B_nonneg := by simp
  B_rowsum := by simp
  A := fun _ _ => 1
  A_nonneg := by simp
  A_colsum := by simp
  q₀ := fun _ => 1
  q₀_nonneg := by simp
  q₀_sum := by simp

def trial : Trial Unit Unit Bool 1 where
  gen := ⟨model, Preference.constant (fun _ => 1) (fun _ => zero_le_one), Habit.uniform _⟩
  betaPrior := ⟨1,one_pos⟩
  horizon_pos := Nat.one_pos

def obs : ℕ → Unit := fun _ => ()
abbrev mass := trial.actionMass obs trial.betaPrior 0 Nat.one_pos

theorem equal (a b : Bool) : mass a = mass b := by
  have one (u : Bool) : mass u = trial.policyPosterior obs trial.betaPrior 0 (fun _ => u) := by
    unfold mass Trial.actionMass
    rw [Finset.sum_eq_single (fun _ => u)]
    · simp
    · intro π _ h
      exact if_neg fun e => h (funext fun i => by rw [Subsingleton.elim i 0]; exact e)
    · simp
  rw [one,one]
  unfold Trial.policyPosterior extendedPolicyPosterior extendedPolicyWeight
  dsimp only
  rw [trial.freeEnergy_zero obs (fun _ => a) (fun _ => b)]
  simp [Trial.expectedFreeEnergy, Trial.beliefUnder, expectedFreeEnergy, horizonEFE_one,
    stepTerm, stepRisk, stepAmbiguity, predictedOutcome, rolloutState, Trial.noveltyFrom,
    Trial.noveltyStep, planningModel, trial, model, Habit.uniform]

theorem tied : tiedActions trial obs trial.betaPrior 0 Nat.one_pos = {false,true} := by
  ext u
  rw [mem_tiedActions]
  exact iff_of_true (fun v => (equal v u).le) (by cases u <;> simp)

theorem choices :
    choose trial obs trial.betaPrior 0 Nat.one_pos (some ⟨0⟩) = some (false, some ⟨0⟩) ∧
    choose trial obs trial.betaPrior 0 Nat.one_pos (some ⟨1/2⟩) = some (true, some ⟨1/2⟩) ∧
    choose trial obs trial.betaPrior 0 Nat.one_pos none = none := by
  have order : ({false,true} : Finset Bool).sort = [false,true] := by
    rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]
  have count : ({false,true} : Finset Bool).card = 2 := by decide
  simp only [choose,tied,drawAt,order,count]
  decide +kernel

end Example
end
end DarkTower.AIF.TurnDraw
