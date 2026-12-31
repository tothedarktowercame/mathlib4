import DarkTower.WarMachine.CascadeSpec
import DarkTower.WarMachine.SelectionCascadeTrial

/-!
Each constructed cascade keeps its own menu index, even when two compile alike.
The library supplies the interpretation and order. We keep the last occurrence
of each interpreted pattern in that order. A unit without a step refuses by name.
Rank, ties, the budget, the explanation record and the origin of the field
reading are open.
-/
namespace DarkTower.WarMachine.SelectionPolicyConstruction
open CascadeSpec SelectionGOverCascades SelectionCascadeTrial
open SelectionBenefitScore SelectionR1 CTauClassPreference R1ThreeAxes
open R20Step (Target SelectionStep)
noncomputable section

structure Code (L : Library) where
  order : List PatternId
  unique : order.Nodup
  covers : order.toFinset = L
  pattern : PatternId → Option SelectionPattern
  step : SelectionPattern → SelectionStep

inductive CompileFailure (L : Library) where
  | unmapped (u : CascadeSpec.Unit L)

variable {L : Library} (code : Code L) (c : Cascade L)

def patterns := ((code.order.filter fun id => decide (id ∈ c.units.image (·.pattern))).filterMap
  code.pattern).dedup

def compile : Except (CompileFailure L) SelectionPolicy :=
  match c.units.toList.find? (fun u => (code.pattern u.pattern).isNone) with
  | some u => .error (.unmapped u)
  | none => .ok ⟨patterns code c, (patterns code c).map code.step⟩
theorem missingUnit (u : CascadeSpec.Unit L) (hu : u ∈ c.units)
    (miss : code.pattern u.pattern = none) :
    ∃ v ∈ c.units, code.pattern v.pattern = none ∧ compile code c = .error (.unmapped v) := by
  unfold compile
  split
  · rename_i v eq
    have hv := List.find?_eq_some_iff_append.mp eq
    refine ⟨v, ?_, by simpa using hv.1, rfl⟩
    obtain ⟨as, bs, hs, _⟩ := hv.2
    exact Finset.mem_toList.mp (by rw [hs]; simp)
  · rename_i eq
    exact False.elim (List.find?_eq_none.mp eq u (Finset.mem_toList.mpr hu) (by simp [miss]))

theorem ordered {pol : SelectionPolicy} (h : compile code c = .ok pol) :
    pol.patterns = patterns code c ∧ pol.steps = pol.patterns.map code.step := by
  unfold compile at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

theorem nodup {pol : SelectionPolicy} (h : compile code c = .ok pol) : pol.patterns.Nodup := by
  rw [(ordered code c h).1]; exact List.nodup_dedup _

theorem size {pol : SelectionPolicy} (h : compile code c = .ok pol) : pol.patterns.length ≤ L.card := by
  rw [(ordered code c h).1]
  unfold patterns
  have len : code.order.length = L.card := by rw [← List.toFinset_card_of_nodup code.unique, code.covers]
  exact (List.dedup_sublist _).length_le.trans
    ((List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans len.le))

theorem noveltyBound {pol : SelectionPolicy} (h : compile code c = .ok pol)
    (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (edges : ∀ i j, ¬ Proof2.ContainmentOrder.containmentOrder (pat pol) i j)
    (guards : ∀ i, CascadeTransition.guard (pat pol i) {.ready, .placedWork})
    (yielded : ∃ i, SelectionToken.canBegin ∈ (pat pol i).produces) :
    pol.patterns.length * (1 / 4 : ℝ) ≤ L.card * (1 / 4 : ℝ) ∧
      benefitScore pol {.ready, .placedWork} q lo hi .focused 1 pref =
      .ok (riskTwo q (11/23) (1/23) - pol.patterns.length * (1 / 4 : ℝ)) :=
  ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast size code c h) (by norm_num),
    SelectionCascadeScores.Example.placedScore pol q lo hi edges guards yielded⟩

theorem repeats (pol : SelectionPolicy) (h : pol.patterns = [.onlyWhatCanStartNow, .onlyWhatCanStartNow]) :
    compile code c ≠ .ok pol := by
  intro eq; have no := nodup code c eq; simp [h] at no

variable (r : Reading L) (g : PatternGraph L) (p : Params) (ret : RetractionSpec L)
abbrev members := (construct r g p ret).members
abbrev Index := Fin (members r g p ret).length
def table (i : Index r g p ret) := compile code ((members r g p ret).get i)

theorem coverage (x : Cascade L) (hx : x ∈ members r g p ret) :
    ∃! i : Index r g p ret, (members r g p ret).get i = x ∧ table code r g p ret i = compile code x := by
  obtain ⟨i, hi⟩ := List.get_of_mem hx
  refine ⟨i, ⟨hi, by rw [table, hi]⟩, fun j hj => ?_⟩
  have nd : (members r g p ret).Nodup :=
    (members_structurally_distinct r g p ret).imp (fun h e => h (congrArg _ e))
  exact nd.get_inj_iff.mp (hj.1.trans hi.symm)

theorem refused (i : Index r g p ret) (f : CompileFailure L)
    (h : table code r g p ret i = .error f) :
    ¬ (∀ j, ∃ pol, table code r g p ret j = .ok pol) := by
  intro ok; obtain ⟨_, eq⟩ := ok i; rw [h] at eq; cases eq

def menu {B : Type} (field : List R20Step.Candidate) (facts : Target → SelectionFacts)
    (link : Target → Option B) (reading : B → Option (Belief BenefitState))
    (focus : Target) (rel : Target → Target → R20Step.TargetRelation)
    (C : Fin 1 → Holes.ProbabilityKernel Unit EndingClass)
    (ok : ∀ i, ∃ pol, table code r g p ret i = .ok pol) : Menu (members r g p ret).length B :=
  ⟨fun i => (ok i).choose, field, facts, link, reading, focus, rel, C, fun _ => SelectionLumped.certainChance⟩

theorem compiled {B : Type} (field : List R20Step.Candidate) (facts : Target → SelectionFacts)
    (link : Target → Option B) (reading : B → Option (Belief BenefitState))
    (focus : Target) (rel : Target → Target → R20Step.TargetRelation)
    (C : Fin 1 → Holes.ProbabilityKernel Unit EndingClass)
    (ok : ∀ i, ∃ pol, table code r g p ret i = .ok pol) (i : Index r g p ret) :
    table code r g p ret i = .ok ((menu code r g p ret field facts link reading focus rel C ok).policies i) :=
  (ok i).choose_spec

namespace Example
open SelectionCascadeScores.Example SelectionMissionScore
open SelectionCascadeTrial.Example (R)
abbrev lib := fixtureLibrary
def graph : PatternGraph lib := ⟨∅, by simp⟩
def params : Params := ⟨0, fun _ => 0⟩
def ret0 : RetractionSpec lib :=
  ⟨fun _ _ _ => [], by simp, by simp, by simp, by simp, by simp, by simp⟩
def step : SelectionPattern → SelectionStep
  | .servesAWay => .gate (fun x => (placed x.target).placedWork)
  | _ => .readyGate
def coding : Code lib :=
  ⟨[0, 2, 1], by decide, by decide, fun id => some (if id = 1 then .servesAWay else .onlyWhatCanStartNow),
    step⟩
abbrev cs := members fixtureReading graph params ret0
theorem keep (xs : List (Cascade lib)) (h : (xs.map (fun x => x.units.image (·.pattern))).Nodup) :
    structuralDedup xs = xs := by
  induction xs with
  | nil => rw [structuralDedup]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have retain : xs.filter (structurallyDifferent x) = xs := by
      apply List.filter_eq_self.mpr
      intro y hy
      simp only [structurallyDifferent, bne_iff_ne]
      intro e
      apply h.1
      have hh := congrArg (fun z : StructuralIdentity => z.units.image Prod.snd) e
      simp [Cascade.structuralIdentity, Finset.image_image] at hh
      change x.units.image (·.pattern) = y.units.image (·.pattern) at hh
      rw [hh]; exact List.mem_map_of_mem hy
    rw [structuralDedup, retain, ih h.2]

theorem rawShape : (allReadingCascades fixtureReading).map (fun x => x.units.image (·.pattern)) =
    [{0, 2}, {1, 2}, {0, 1, 2}] := by decide +kernel

theorem shape : cs.map (fun x => x.units.image (·.pattern)) = [{0, 2}, {1, 2}, {0, 1, 2}] := by
  rw [show cs = structuralDedup (allReadingCascades fixtureReading) from
    construct_k_zero _ _ _ _ rfl]
  rw [keep _ (by rw [rawShape]; decide), rawShape]

theorem count : cs.length = 3 := by simpa using congrArg List.length shape
def idx (i : Fin 3) : Index fixtureReading graph params ret0 := ⟨i.val, count.symm ▸ i.isLt⟩
theorem compileAt (i : Index fixtureReading graph params ret0) :
    table coding fixtureReading graph params ret0 i =
      .ok (if i.val = 0 then policy else ⟨extra.patterns, [.readyGate, step .servesAWay]⟩) := by
  let c := cs.get i
  have none : c.units.toList.find? (fun u => (coding.pattern u.pattern).isNone) = none := by
    simp [List.find?_eq_none, coding]
  have hi : i.val < 3 := by simpa only [count] using (show i.val < cs.length from i.isLt)
  have hs : c.units.image (·.pattern) = ([{0, 2}, {1, 2}, {0, 1, 2}] : List Library)[i.val]'(by
      simp only [List.length_cons, List.length_nil]; exact hi) := by
    have eq := congrArg (fun xs : List Library => xs[i.val]?) shape
    rw [List.getElem?_map, List.getElem?_eq_getElem (by exact i.isLt), List.getElem?_eq_getElem] at eq
    · exact Option.some.inj eq
    · simp only [List.length_cons, List.length_nil]; exact hi
  change compile coding c = _
  rw [compile, none, patterns, hs]
  interval_cases i.val <;> simp [coding, extra, policy, step]

def ok (i : Index fixtureReading graph params ret0) : ∃ pol, table coding fixtureReading graph params ret0 i = .ok pol :=
  ⟨_, compileAt i⟩
def built := menu coding fixtureReading graph params ret0 roster placed (targetLink links)
  store 1 R20Step.outerExampleRelation pref ok

theorem policies (i : Index fixtureReading graph params ret0) :
    built.policies i = if i.val = 0 then policy else ⟨extra.patterns, [.readyGate, step .servesAWay]⟩ :=
  Except.ok.inj ((ok i).choose_spec.symm.trans (compileAt i))

theorem twins : idx 1 ≠ idx 2 ∧ built.policies (idx 1) = built.policies (idx 2) := by
  refine ⟨by intro h; exact (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val h), ?_⟩
  rw [policies, policies]; rfl

def value (i : Index fixtureReading graph params ret0) :=
  if i.val = 0 then R (1/7) - 1/4 else R (1/7) - 1/2
theorem rows (i : Index fixtureReading graph params ret0) :
    row built i = (some 1, some (.ok (value i))) := by
  unfold row; rw [policies]
  unfold value; split
  · exact firstScore
  · exact extraScore
def accepted : Admitted built := fun i => ⟨_, congrArg Prod.snd (rows i)⟩
local instance : NeZero cs.length := ⟨by rw [count]; decide⟩
theorem G (E : DarkTower.AIF.Habit (DarkTower.AIF.Policy (Index fixtureReading graph params ret0) 1))
    (β : DarkTower.AIF.PolicyPrecision.PolicyTemperature)
    (π : DarkTower.AIF.Policy (Index fixtureReading graph params ret0) 1) :
    (trial built accepted E β).gFrom (bel built accepted E β) π 0 = ↑(value (π 0)) :=
  exactG _ _ _ _ _ (congrArg Prod.snd (rows _))

def partialCode : Code lib := { coding with pattern := fun id => if id = 1 then none else coding.pattern id }
def lost : CascadeSpec.Unit lib := ⟨1, 1, by decide, some (0, 1)⟩
theorem unmapped : table partialCode fixtureReading graph params ret0 (idx 1) = .error (.unmapped lost) := by
  let c := cs.get (idx 1)
  have hc : c.units = {lost, ⟨2, 2, by decide, some (1, 0)⟩} := by
    have hh : cs.map CascadeSpec.Cascade.units = [
      {⟨0, 0, by decide, some (0, 0)⟩, ⟨2, 2, by decide, some (1, 0)⟩},
      {lost, ⟨2, 2, by decide, some (1, 0)⟩},
      {⟨0, 0, by decide, some (0, 0)⟩, lost, ⟨2, 2, by decide, some (1, 0)⟩}] := by
      rw [show cs = allReadingCascades fixtureReading from
        (construct_k_zero _ _ _ _ rfl).trans (keep _ (by rw [rawShape]; decide))]
      decide +kernel
    have eq := congrArg (fun xs : List (Finset (CascadeSpec.Unit lib)) => xs[1]?) hh
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [count]; decide)] at eq
    exact Option.some.inj eq
  obtain ⟨v, hv, ev, eq⟩ := missingUnit partialCode c lost (by rw [hc]; simp) rfl
  rw [hc] at hv
  rcases Finset.mem_insert.mp hv with h | h
  · rw [h] at eq; exact eq
  · rw [Finset.mem_singleton.mp h] at ev; cases ev
end Example
end
end DarkTower.WarMachine.SelectionPolicyConstruction
