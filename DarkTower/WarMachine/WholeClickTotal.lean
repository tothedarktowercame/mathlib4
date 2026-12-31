import DarkTower.WarMachine.WholeClickDelivered

/-!
The selected target comes from the same ledger as the lookup. Admission
already requires a pin and a remaining benefit. The reader supplies the
two remaining agreements, between field and text and between key and save.
-/
namespace DarkTower.WarMachine.WholeClickTotal
open WholeClick (ClickInput ClickRecord MissionId lookup)
open WholeClickDelivered (ready)
open SelectionRunRecord
open SelectionMissionField (Row atTarget field)
open SelectionBenefitUnrealised (intake)
open LifecycleClick (Action Saved Verdict)
open R20Step (Target)
open DarkTower.AIF PolicyPrecision
noncomputable section

private theorem chosenField {n : ℕ} {B : Type} (m : SelectionCascadeTrial.Menu n B)
    {L : CascadeSpec.Library} (d : SelectionStepLists.StepCode L) (β : PolicyTemperature)
    (draw : Option SelectionDraw.Draw) (budget : ℕ) {t : Target}
    (h : SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun m d β draw budget) = some t) :
    ∃ c ∈ m.field, c.target = t := by
  unfold SelectionSurvivors.liveRun at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i g _
  let y := SelectionSurvivors.expand m
  let k := SelectionSurvivors.keys m
  let E := Habit.uniform (Policy (Fin (SelectionSurvivors.N m)) 1)
  change SelectionExpandedExplanation.chosen (SelectionSurvivors.receipt _ _
    (SelectionDecision.run y k E β g draw)) = some t at h
  rw [SelectionDecision.run] at h
  split at h
  · split at h <;> cases h
  rename_i hn
  letI : NeZero (SelectionSurvivors.N m) := ⟨hn⟩
  split at h
  · rename_i ok
    cases e : SelectionDecision.decide y k ok E β g draw with
    | error => rw [e] at h; cases h
    | ok o =>
      rw [e] at h
      cases o with
      | abstainEmptyField | stopEpoch => cases h
      | chosen a is ties used =>
        obtain ⟨_,_,_,j,_,hj,_⟩ := SelectionDecision.sound y k ok E β g e
        have hp : SelectionCascadeTrial.pick y j = some t := by
          rw [← hj] at h
          exact h
        rw [show y = SelectionSurvivors.expand m from rfl, SelectionSurvivors.forced] at hp
        obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp (List.get_mem (SelectionSurvivors.pairs m) j)
        obtain ⟨u,hu,eq⟩ := List.mem_map.mp ht
        obtain ⟨c,hc,ec⟩ := List.mem_map.mp (List.mem_toFinset.mp ((Finset.mem_sort _).mp hu))
        exact ⟨c, R20Step.applySelectionCascade_mem (List.mem_filter.mp hc).1,
          ec.trans ((Prod.mk.inj eq).2.trans (Option.some.inj hp))⟩
  · cases h

theorem selected_lookup (i : ClickInput) (t : Target) (h : selected (run i.raw) = some t) :
    ∃ r, lookup i t = some r := by
  obtain ⟨a,ha,g,_,pick⟩ := sound _ (complete i.raw) h
  obtain ⟨c,hc,rfl⟩ := chosenField _ _ _ _ _ pick
  change c ∈ field (intake a) at hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  simp [lookup, ha, Except.toOption, atTarget, SelectionMissionField.target, j.isLt]

theorem lookup_facts (i : ClickInput) (t : Target) (r : Row String) (h : lookup i t = some r) :
    r ∈ i.raw.roster ∧ r.kind ≠ .set [] ∧ r.pin.isSome := by
  have mem := (WholeClickDelivered.candidate i.raw t r h).1
  unfold lookup at h
  cases e : dispose i.raw with
  | error => rw [e] at h; cases h
  | ok a =>
    rw [e] at h
    change atTarget (intake a) t = some r at h
    unfold atTarget at h
    split at h
    · contradiction
    have hc := List.mem_of_getElem? h
    simp [SelectionMissionField.candidates, intake, List.mem_filterMap] at hc
    obtain ⟨z, hz, he⟩ := hc
    have eq : z.row = r ∧ z.status = .old (.old .candidate) := by
      cases hs : z.status <;> simp [hs] at he
      next d => cases d <;> simp_all
    unfold dispose SelectionBenefitUnrealised.dispose at e
    cases d : SelectionBenefitRequired.dispose i.raw.pub i.raw.roster i.raw.stated with
    | error => rw [d] at e; cases e
    | ok xs =>
      rw [d] at e
      cases e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      have hw := (SelectionBenefitUnrealised.worthDoing _ _ _).mp eq.2
      refine ⟨mem, ?_, eq.1 ▸ hw.1⟩
      intro bad
      have nonempty := hw.2.2.2.1
      rw [show u.1 = r from eq.1, bad] at nonempty
      simp [SelectionBenefitUnrealised.names] at nonempty

private theorem failure_kind (i : ClickInput) {r : RunRecord} {f : WholeClick.Failure}
    (h : WholeClick.decide i = .error r f) :
    (∃ id, f = .staleReading id) ∨ ∃ id, f = .wrongSavedId id := by
  unfold WholeClick.decide at h
  dsimp only at h
  split at h
  · cases h
  rename_i t sel
  obtain ⟨row, found⟩ := selected_lookup i t sel
  have facts := lookup_facts i t row found
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp facts.2.2
  simp only [found, dif_neg facts.2.1, hp] at h
  split at h
  · cases h; exact .inl ⟨_,rfl⟩
  split at h
  · cases h; exact .inr ⟨_,rfl⟩
  cases h

theorem no_missingTarget (i : ClickInput) (r : RunRecord) (t : Target) :
    WholeClick.decide i ≠ .error r (.missingTarget t) := fun h => by simpa using failure_kind i h

theorem no_emptySet (i : ClickInput) (r : RunRecord) (id : MissionId) :
    WholeClick.decide i ≠ .error r (.emptySet id) := fun h => by simpa using failure_kind i h

theorem no_missingPin (i : ClickInput) (r : RunRecord) (id : MissionId) :
    WholeClick.decide i ≠ .error r (.missingPin id) := fun h => by simpa using failure_kind i h

def Consistent (i : ClickInput) : Prop :=
  (∀ r ∈ i.raw.roster, ∀ p, r.pin = some p → (i.text r.id).FreshFor p) ∧
  ∀ id s, i.saved id = some s → s.mission.entry.id = id

theorem feed_kept (i : ClickInput) (h : Consistent i) : Consistent (ready i) := by
  refine ⟨?_,h.2⟩
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact h.1 x hx

theorem resume_id (i : ClickInput) (h : Consistent i) (x : LifecycleStart.StartInput) :
    (LifecycleClick.resume x (i.saved x.id)).mission.entry.id = x.id := by
  cases e : i.saved x.id with
  | none => rfl
  | some s => exact h.2 _ _ e

theorem no_error (i : ClickInput) (h : Consistent i) (v : Verdict) :
    (WholeClickDelivered.click i v).kind = .noMission ∨
    ∃ id a, (WholeClickDelivered.click i v).kind = .work id a := by
  have hc := feed_kept i h
  unfold WholeClickDelivered.click WholeClick.click WholeClick.decide
  dsimp only
  split
  · exact .inl rfl
  rename_i t sel
  obtain ⟨row, found⟩ := selected_lookup (ready i) t sel
  have facts := lookup_facts (ready i) t row found
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp facts.2.2
  have fresh := hc.1 row facts.1 p hp
  let x := LifecycleStart.fromRow row ((ready i).text row.id) facts.2.1
  have same := resume_id (ready i) hc x
  simp only [found, dif_neg facts.2.1, hp,
    if_neg (not_or.mpr ⟨not_not.mpr fresh.1, not_not.mpr fresh.2⟩)]
  split
  · rename_i bad
    exact (bad same).elim
  exact .inr ⟨_,_,rfl⟩

private theorem apply_id (c : LifecycleClick.View) (s : Saved) (a : Action) (v : Verdict) :
    (LifecycleClick.apply c s a v).mission.entry.id = s.mission.entry.id := by
  cases a <;> cases v <;> simp only [LifecycleClick.apply] <;> try rfl
  all_goals split <;> try rfl
  all_goals split <;> try rfl
  all_goals simp only [apply_ite, LifecycleFirstFit.write, ite_self]

theorem consistent_kept (i : ClickInput) (h : Consistent i) (v : Verdict) :
    Consistent { i with saved := WholeClickDelivered.store' i v } := by
  refine ⟨h.1, ?_⟩
  intro id z
  unfold WholeClickDelivered.store' WholeClick.store' WholeClick.click
  cases d : WholeClick.decide (ready i) with
  | noMission | error => exact h.2 id z
  | work r t row x s c a =>
    have w := WholeClick.chosen_is_layer1 _ d
    have same : s.mission.entry.id = row.id := by
      rw [w.2.2.2.2.1, ← w.2.2.2.1]
      exact resume_id (ready i) (feed_kept i h) x
    change Function.update i.saved row.id (some (LifecycleClick.apply c s a v)) id = some z → _
    by_cases e : id = row.id
    · subst id
      simp only [Function.update_self, Option.some.injEq]
      rintro rfl
      exact (apply_id c s a v).trans same
    · rw [Function.update_of_ne e]
      exact h.2 id z

inductive Record where
  | noMission (r : RunRecord)
  | work (r : RunRecord) (id : MissionId) (action : Action) (verdict : Verdict)
      (before after : Saved) (delivered : Bool)

def Record.original : Record → ClickRecord
  | .noMission r => .noMission r
  | .work r id a v s z b => .work r id a v s z b

private def decode (c : ClickRecord)
    (h : c.kind = .noMission ∨ ∃ id a, c.kind = .work id a) : Record := by
  cases c with
  | noMission r => exact .noMission r
  | work r id a v s z b => exact .work r id a v s z b
  | error => simp [ClickRecord.kind] at h

def click (i : ClickInput) (h : Consistent i) (v : Verdict) : Record :=
  decode (WholeClickDelivered.click i v) (no_error i h v)

theorem agrees (i : ClickInput) (h : Consistent i) (v : Verdict) :
    (click i h v).original = WholeClickDelivered.click i v := by
  unfold click
  generalize no_error i h v = ok
  generalize WholeClickDelivered.click i v = c at ok ⊢
  cases c <;> try rfl
  simp [ClickRecord.kind] at ok

namespace Example
open WholeClick.Example (i₁ i₂ i₃ v₁ v₂ input3 raw)
open WholeClickDelivered.Example (first4 second4 next raw4)

theorem one : Consistent i₁ := by
  refine ⟨?_, by simp [i₁,input3]⟩
  intro r hr p hp
  simp [i₁,input3,raw] at hr
  rcases hr with rfl | rfl | rfl <;> cases hp <;> exact ⟨rfl,rfl⟩

theorem two : Consistent i₂ := by
  change Consistent (input3 i₂.saved)
  rw [← WholeClickDelivered.Example.clicks_1_2_same.2.1]
  exact consistent_kept i₁ one v₁

theorem three : Consistent i₃ := by
  change Consistent (input3 i₃.saved)
  rw [← WholeClickDelivered.Example.clicks_1_2_same.2.2.2]
  exact consistent_kept i₂ two v₂

theorem four (st : WholeClick.Store) (h : Consistent (input3 st)) :
    Consistent {input3 st with raw := raw4} := by
  refine ⟨?_,h.2⟩
  intro r hr p hp
  simp [raw4] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> cases hp <;> exact ⟨rfl,rfl⟩

theorem firstFour : Consistent first4 := four _ one
theorem secondFour : Consistent second4 := four _ two
theorem nextFour : Consistent next := four _ three

end Example
end
end DarkTower.WarMachine.WholeClickTotal
