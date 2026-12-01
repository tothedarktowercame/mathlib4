import DarkTower.WarMachine.Proof2.ChannelIdentity
import DarkTower.WarMachine.Proof2.KernelAtCounts
import DarkTower.WarMachine.Proof2.ObservationAtMachine

/-!
# Adjudication records at a realised token observation

Da Costa et al. 2020 equation (21)
(`/home/joe/code/futon2/holes/labs/wm-contract/refs/dacosta2020.txt:943-953`)
accumulates observation--state mappings into Dirichlet counts; the sentence
following the equation says that the update counts how often a particular
mapping between states and observations has been observed (`:953-955`).

Here the observation is the realised token set supplied by the world.  It is
not derived from `ObservationAtMachine.machineObservationLaw`: that declaration
states a probability law, while the realised draw remains an input
(`ObservationAtMachine.lean:14-16`).  Reference labels, false-positive and
false-negative adjudication, and mechanism identity are additional structures
already stated in `AdjudicationCounts` and `ChannelIdentity`; they are not
attributed to Da Costa et al.

Checkedness is retained explicitly.  Absence from `observed` is recorded as
`false` only for a subject in `checked`; subjects outside `checked` produce no
record.  `Finset.toList` supplies the deterministic, duplicate-free record
order.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.RecordsAtObservation

open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.ChannelIdentity
open DarkTower.WarMachine.Proof2.KernelAtCounts

noncomputable section

variable {κ V : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]

/-- One checked subject's adjudication record at a realised token observation.
The caller uses this only for `v ∈ checked`; `recordsFromObservation` enforces
that restriction. -/
def recordFromObservation (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) : Record κ V where
  tokenClass := classOf v
  subject := v
  recorded := some (decide (v ∈ observed))
  admitted := reference v

theorem recordFromObservation_tokenClass (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) :
    (recordFromObservation classOf checked observed reference v).tokenClass = classOf v := rfl

theorem recordFromObservation_subject (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) :
    (recordFromObservation classOf checked observed reference v).subject = v := rfl

theorem recordFromObservation_recorded (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) :
    (recordFromObservation classOf checked observed reference v).recorded =
      some (decide (v ∈ observed)) := rfl

theorem recordFromObservation_admitted (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) :
    (recordFromObservation classOf checked observed reference v).admitted = reference v := rfl

/-- One record for every checked subject, in `checked.toList` order. -/
def recordsFromObservation (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) : List (Record κ V) :=
  checked.toList.map (recordFromObservation classOf checked observed reference)

/-- Every checked subject contributes its record. -/
theorem record_mem_recordsFromObservation (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) (hv : v ∈ checked) :
    recordFromObservation classOf checked observed reference v ∈
      recordsFromObservation classOf checked observed reference := by
  apply List.mem_map.mpr
  exact ⟨v, by simpa using hv, rfl⟩

/-- Every built record names a checked subject. -/
theorem subject_mem_checked_of_mem_recordsFromObservation
    (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (r : Record κ V)
    (hr : r ∈ recordsFromObservation classOf checked observed reference) :
    r.subject ∈ checked := by
  simp only [recordsFromObservation, List.mem_map] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  simpa [recordFromObservation] using hv

/-- No built record can name a subject outside the checked set. -/
theorem no_record_for_not_checked (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (v : V) (hv : v ∉ checked) :
    ¬ ∃ r ∈ recordsFromObservation classOf checked observed reference, r.subject = v := by
  rintro ⟨r, hr, hrs⟩
  have := subject_mem_checked_of_mem_recordsFromObservation classOf checked observed reference r hr
  exact hv (hrs ▸ this)

/-- The observation records wrapped as labels, stamped by the supplied current
mechanism for each class. -/
def labelsFromObservation (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (stamp : κ → Mechanism) : List (Label κ V) :=
  (recordsFromObservation classOf checked observed reference).map fun r =>
    { record := r, mechanism := some (stamp r.tokenClass) }

/-- Reading labels at `loaded` keeps exactly the records whose supplied stamp
agrees with the loaded mechanism. -/
theorem recordsFor_labelsFromObservation (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (stamp loaded : κ → Mechanism) :
    recordsFor loaded (labelsFromObservation classOf checked observed reference stamp) =
      (recordsFromObservation classOf checked observed reference).filter
        (fun r => decide (stamp r.tokenClass = loaded r.tokenClass)) := by
  unfold recordsFor currentPopulation labelsFromObservation
  generalize recordsFromObservation classOf checked observed reference = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : stamp r.tokenClass = loaded r.tokenClass
    · simp [h, ih]
    · simp [h, ih]

/-- When every label carries the loaded mechanism, all observation records are
the current population. -/
theorem recordsFor_labelsFromObservation_current
    (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (loaded : κ → Mechanism) :
    recordsFor loaded (labelsFromObservation classOf checked observed reference loaded) =
      recordsFromObservation classOf checked observed reference := by
  simp [recordsFor_labelsFromObservation]

/-- A record in a stale-stamped class is absent from the population read at the
loaded mechanisms. -/
theorem stale_class_record_excluded (classOf : V → κ) (checked observed : Finset V)
    (reference : V → Option Admitted) (stamp loaded : κ → Mechanism)
    (v : V) (_hv : v ∈ checked) (hstale : stamp (classOf v) ≠ loaded (classOf v)) :
    recordFromObservation classOf checked observed reference v ∉
      recordsFor loaded (labelsFromObservation classOf checked observed reference stamp) := by
  rw [recordsFor_labelsFromObservation]
  simp [recordFromObservation, hstale]

/-- The counted kernel whose records are built from the realised observation
and restricted to labels bearing the loaded mechanism identity. -/
def machineKernelAtObservation (classOf : V → κ) (kindOf : κ → ClassKind)
    (checked observed : Finset V) (reference : V → Option Admitted)
    (stamp loaded : κ → Mechanism) : Except (KernelAbsence V) (CountedKernel V) :=
  machineKernel
    (recordsFor loaded (labelsFromObservation classOf checked observed reference stamp))
    classOf kindOf

/-- The observation binding is definitionally `machineKernel` at the records
surviving the current-mechanism filter. -/
theorem machineKernelAtObservation_eq (classOf : V → κ) (kindOf : κ → ClassKind)
    (checked observed : Finset V) (reference : V → Option Admitted)
    (stamp loaded : κ → Mechanism) :
    machineKernelAtObservation classOf kindOf checked observed reference stamp loaded =
      machineKernel
        ((recordsFromObservation classOf checked observed reference).filter
          (fun r => decide (stamp r.tokenClass = loaded r.tokenClass))) classOf kindOf := by
  simp [machineKernelAtObservation, recordsFor_labelsFromObservation]

/-- Changing a realised observation on a checked subject changes the resulting
record list. -/
theorem recordsFromObservation_ne_of_checked_membership_ne
    (classOf : V → κ) (checked observed₁ observed₂ : Finset V)
    (reference : V → Option Admitted) (v : V) (hv : v ∈ checked)
    (hdiff : (v ∈ observed₁) ≠ (v ∈ observed₂)) :
    recordsFromObservation classOf checked observed₁ reference ≠
      recordsFromObservation classOf checked observed₂ reference := by
  intro h
  have hm : recordFromObservation classOf checked observed₁ reference v ∈
      recordsFromObservation classOf checked observed₂ reference := by
    rw [← h]
    exact record_mem_recordsFromObservation classOf checked observed₁ reference v hv
  simp only [recordsFromObservation, List.mem_map] at hm
  obtain ⟨w, hw, heq⟩ := hm
  have hvw : v = w := by
    simpa [recordFromObservation] using (congrArg Record.subject heq).symm
  subst w
  have hr := congrArg Record.recorded heq
  simp only [recordFromObservation] at hr
  apply hdiff
  simpa using (Option.some.inj hr).symm

#print axioms recordFromObservation
#print axioms recordFromObservation_tokenClass
#print axioms recordFromObservation_subject
#print axioms recordFromObservation_recorded
#print axioms recordFromObservation_admitted
#print axioms recordsFromObservation
#print axioms record_mem_recordsFromObservation
#print axioms subject_mem_checked_of_mem_recordsFromObservation
#print axioms no_record_for_not_checked
#print axioms labelsFromObservation
#print axioms recordsFor_labelsFromObservation
#print axioms recordsFor_labelsFromObservation_current
#print axioms stale_class_record_excluded
#print axioms machineKernelAtObservation
#print axioms machineKernelAtObservation_eq
#print axioms recordsFromObservation_ne_of_checked_membership_ne

end
end DarkTower.WarMachine.Proof2.RecordsAtObservation
