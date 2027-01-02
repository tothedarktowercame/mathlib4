import DarkTower.WarMachine.WholeClickDelivered

/-!
The selected target comes from the same ledger as the lookup. Admission
already requires a pin and a remaining benefit. The reader supplies the
two remaining agreements, between field and text and between key and save.
-/
namespace DarkTower.WarMachine.WholeClickTotal
open WholeClick (ClickInput ClickRecord MissionId lookup Reply Trace drive)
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

theorem selected_lookup (i : ClickInput) (t : Target) (h : selected (run i.fed) = some t) :
    ∃ r, lookup i t = some r := by
  obtain ⟨a,ha,g,_,pick⟩ := sound _ (complete i.fed) h
  obtain ⟨c,hc,rfl⟩ := chosenField _ _ _ _ _ pick
  change c ∈ field (intake a) at hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  simp [lookup, ha, Except.toOption, atTarget, SelectionMissionField.target, j.isLt]

theorem lookup_facts (i : ClickInput) (t : Target) (r : Row String) (h : lookup i t = some r) :
    r ∈ i.fed.roster ∧ r.kind ≠ .set [] ∧ r.pin.isSome := by
  have mem := (WholeClickDelivered.candidate i.fed t r h).1
  unfold lookup at h
  cases e : dispose i.fed with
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
    cases d : SelectionBenefitRequired.dispose i.fed.pub i.fed.roster i.fed.stated with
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
    (LifecycleClick.resumeOn x (i.fact x.id) (i.saved x.id) (i.conditions x.id)).mission.entry.id = x.id := by
  cases e : i.saved x.id with
  | none =>
    cases i.conditions x.id with
    | none => rfl
    | some l =>
      simp only [LifecycleClick.resumeOn]
      split <;> rfl
  | some s =>
    cases i.conditions x.id with
    | none => exact h.2 _ s e
    | some l =>
      simp only [LifecycleClick.resumeOn]
      split
      · rfl
      · exact h.2 _ s e

theorem no_error (i : ClickInput) (h : Consistent i) (v : Reply) :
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
  have fresh := hc.1 row (by rw [ready,WholeClickDelivered.readyFed] at facts; exact facts.1) p hp
  let x := LifecycleStart.fromRow row ((ready i).text row.id) facts.2.1
  have same := resume_id (ready i) hc x
  simp only [found, dif_neg facts.2.1, hp,
    if_neg (not_or.mpr ⟨not_not.mpr fresh.1, not_not.mpr fresh.2⟩)]
  split
  · rename_i bad
    exact (bad ((WholeClick.workingId (ready i) _).trans same)).elim
  exact .inr ⟨_,_,rfl⟩

private theorem apply_id (c : LifecycleClick.View) (s : Saved) (a : Action) (v : Verdict) :
    (LifecycleClick.apply c s a v).mission.entry.id = s.mission.entry.id := by
  have keep (es : List (LifecycleClick.SplitEntry Unit)) (t : Saved) :
      (es.foldr (fun e z => if e.active then LifecycleSplit.restoreRows z e.proposal else z) t).mission.entry.id = t.mission.entry.id := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold LifecycleSplit.restoreRows; split <;> exact ih
      · exact ih
  have restore (t : Saved) : (LifecycleSplit.restoreCompleted t).mission.entry.id = t.mission.entry.id := keep _ _
  have splitId (p : LifecycleSplit.Proposal Unit) : (LifecycleSplit.split ⟨s⟩ p).saved.mission.entry.id = s.mission.entry.id := by
    dsimp only [LifecycleSplit.split]
    split
    · rw [restore]; rfl
    · rfl
  cases a <;> induction v <;> simp only [LifecycleClick.apply] <;> try rfl
  case attemptFill.withReading reply i o ih =>
    cases reply <;> dsimp only <;> try rfl
    all_goals split
    all_goals first | exact (congrArg (·.id) (LifecycleSplit.Refuted.recordedGoal _ _ _ _).2).trans ih | exact ih
  all_goals try
    unfold LifecycleSplit.reviewReply
    split_ifs <;> first | rfl | exact splitId _
  all_goals split <;> try rfl
  all_goals try rw [LifecycleClick.fitKeeps]
  all_goals try split <;> try rfl
  all_goals try simp only [apply_ite, LifecycleFirstFit.write, ite_self]
  all_goals split <;> try rfl
  all_goals split <;> try rfl
  unfold LifecycleSplit.restoreCompleted
  rw [keep]; rfl

theorem trace_id (v : Reply) (n : ℕ) (s : Saved) (c : LifecycleClick.View) (ps : WholeClick.Supply Unit := []) (frame : Option (WholeClick.Frame Unit) := none) (tab : LifecycleCostLearning.Table := LifecycleCostLearning.initial)
    (book : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none) :
    let t := drive v n s c ps frame tab book fuel
    t.last.mission.entry.id = s.mission.entry.id ∧
    ∀ m ∈ t.moves, m.before.mission.entry.id = s.mission.entry.id ∧ m.after.mission.entry.id = s.mission.entry.id := by
  induction n generalizing s c ps tab book with
  | zero => exact ⟨rfl,by simp [drive]⟩
  | succ n ih =>
    rw [drive]
    split <;> try exact ⟨rfl,by simp⟩
    rename_i a p b _
    let m := WholeClick.performed (WholeClick.step s c a (v s c a) p b) c ps fuel
    have same : m.after.mission.entry.id = s.mission.entry.id := by
      cases fuel
      · exact apply_id _ _ _ _
      · simp only [m,WholeClick.performed,if_true,WholeClick.step,WholeClick.resultOf,Option.isSome_none]
        have keep (before : Saved) :
            (SituatedRetyping.remember c s a (v s c a) before).mission = before.mission := by
          unfold SituatedRetyping.remember
          split
          · dsimp only
            repeat' first | rfl | split
          · rfl
        rw [keep]
        unfold SituatedRetyping.write
        split
        · exact apply_id _ _ _ _
        · rename_i w hw
          have change : (LifecycleRetype.retype c s w (v s c a)).mission.entry.id = s.mission.entry.id :=
            apply_id _ _ _ _
          split
          · split
            · exact change
            · rfl
          · exact change

    have start : m.before.mission.entry.id = s.mission.entry.id := by cases fuel <;> rfl
    cases frame <;> dsimp only
    case' some =>
      split
      · refine ⟨same,fun u hu => ?_⟩
        rw [List.mem_singleton] at hu
        subst u
        exact ⟨start,same⟩
    case' none =>
      have rest := ih m.after (SituatedMove.step c s a (v s c a)).2 (WholeClick.extend ps s c a (v s c a)) tab book
      refine ⟨rest.1.trans same,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨start,same⟩
      exact ⟨(rest.2 u hu).1.trans same,(rest.2 u hu).2.trans same⟩
    rename_i f _
    let next := (WholeClick.measure (some f) s c a).elim tab (LifecycleCostLearning.update tab)
    let learned := ({m with receipt := WholeClick.measure (some f) s c a} : WholeClick.Move).learn book
    have rest := ih (WholeClick.afterReceipt m.after next learned) (SituatedMove.step c s a (v s c a)).2 (WholeClick.extend ps s c a (v s c a)) next learned
    refine ⟨rest.1.trans same,fun u hu => ?_⟩
    all_goals rcases List.mem_cons.mp hu with rfl|hu
    all_goals first | exact ⟨start,same⟩ | exact ⟨(rest.2 u hu).1.trans same,(rest.2 u hu).2.trans same⟩

theorem consistent_kept (i : ClickInput) (h : Consistent i) (v : Reply) :
    Consistent { i with saved := WholeClickDelivered.store' i v } := by
  refine ⟨h.1, ?_⟩
  intro id z
  unfold WholeClickDelivered.store' WholeClick.store' WholeClick.click WholeClick.storeAt
  cases d : WholeClick.decide (ready i) with
  | noMission | error => exact h.2 id z
  | work r t row x s c a ps =>
    have w := WholeClick.chosen_is_layer1 _ d
    have same : s.mission.entry.id = row.id := by
      rw [w.2.2.2.2.1, WholeClick.workingId, ← w.2.2.2.1]
      exact resume_id (ready i) (feed_kept i h) x
    let run := drive v WholeClick.plannedLength s c ps i.frame i.costs i.preferences i.fuel
    change WholeClick.closeStore (WholeClick.saveMoves i.saved row.id (run.moves.take WholeClick.plannedLength))
      row.id run WholeClick.plannedLength id = some z → _
    have eq := (trace_id v WholeClick.plannedLength s c ps i.frame i.costs i.preferences i.fuel).1.trans same
    have saved : run.saved.mission.entry.id = row.id := by
      unfold WholeClick.TraceOn.saved
      split <;> exact eq
    rw [List.take_of_length_le (WholeClick.runBounds v _ _ _ ps i.frame i.costs i.preferences i.fuel).1,WholeClick.savedLast v _ s c _ _ ps i.frame i.costs i.preferences i.fuel]
    have last : ∀ t : Saved, t.mission.entry.id = row.id →
        Function.update i.saved row.id (some t) id = some z → z.mission.entry.id = id := by
      intro t ok
      by_cases e : id = row.id
      · subst id
        rw [Function.update_self]
        rintro h
        cases h
        exact ok
      · rw [Function.update_of_ne e]; exact h.2 id z
    have intermediate :
        (if run.moves.isEmpty then i.saved else Function.update i.saved row.id (some (WholeClick.persisted run.last))) id =
          some z → z.mission.entry.id = id := by
      split
      · exact h.2 id z
      · exact last _ eq
    unfold WholeClick.closeStore
    split
    · cases run.ending <;> try exact intermediate
      all_goals
        dsimp only
        by_cases e : id = row.id
        · subst id
          exact (by rw [Function.update_self]; rintro h; cases h; exact saved)
        · exact (by rw [Function.update_of_ne e]; exact intermediate)
    · exact intermediate

inductive Record where
  | noMission (r : RunRecord)
  | work (r : RunRecord) (id : MissionId) (action : SituatedMove.Result) (trace : Trace)

def Record.original : Record → ClickRecord
  | .noMission r => .noMission r
  | .work r id a trace => .work r id a trace

private def decode (c : ClickRecord)
    (h : c.kind = .noMission ∨ ∃ id a, c.kind = .work id a) : Record := by
  cases c with
  | noMission r => exact .noMission r
  | work r id a trace => exact .work r id a trace
  | error => simp [ClickRecord.kind] at h

def click (i : ClickInput) (h : Consistent i) (v : Reply) : Record :=
  decode (WholeClickDelivered.click i v) (no_error i h v)

theorem agrees (i : ClickInput) (h : Consistent i) (v : Reply) :
    (click i h v).original = WholeClickDelivered.click i v := by
  unfold click
  generalize no_error i h v = ok
  generalize WholeClickDelivered.click i v = c at ok ⊢
  cases c <;> try rfl
  simp [ClickRecord.kind] at ok

namespace Example
open WholeClick.Example (i₁ i₂ i₃ replies input3 raw x q)
open WholeClickDelivered.Example (first4 second4 next raw4)

theorem one : Consistent i₁ := by
  refine ⟨?_, by simp [i₁,input3]⟩
  intro r hr p hp
  simp [i₁,input3,raw] at hr
  rcases hr with rfl | rfl | rfl <;> cases hp <;> exact ⟨rfl,rfl⟩

theorem two : Consistent i₂ := by
  change Consistent (input3 i₂.saved)
  refine ⟨one.1,?_⟩
  intro id z
  change i₂.saved id = some z → z.mission.entry.id = id
  rw [WholeClickDelivered.Example.saved1]
  by_cases e : id = "a"
  · subst id
    simp only [Function.update_self,Option.some.injEq]
    rintro rfl
    rw [(LifecycleClick.run_two x q).2.1]
    rfl
  · rw [Function.update_of_ne e]
    exact one.2 id z

theorem three : Consistent i₃ := by
  change Consistent (input3 i₃.saved)
  rw [← WholeClickDelivered.Example.clicks_1_2_same.2.2]
  exact consistent_kept i₁ one replies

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
