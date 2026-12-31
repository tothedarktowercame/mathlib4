import DarkTower.WarMachine.SelectionBenefitRequired

/-!
Retire a mission when the register states all its named benefits. Keep the
remaining names in the account. Realisation takes priority over waiting, after
the pin, delivery, scope and missing-benefit checks. Delivered single links
release needs without retiring other missions that name the same benefit.
The quiet set in this example uses the uniform prior.
-/
namespace DarkTower.WarMachine.SelectionBenefitUnrealised
open SelectionMissionField SelectionMissionNeeds SelectionMissionReading
open SelectionGOverCascades DarkTower.AIF PolicyPrecision
noncomputable section
variable {B : Type} [DecidableEq B]
abbrev Previous := SelectionBenefitRequired.Disposition
inductive Disposition (B : Type) where
  | old (d : Previous B)
  | benefitRealised (bs : List B)
structure Entry (B : Type) where
  row : Row B
  status : Disposition B
  remaining : List B

def names : Link B → List B
  | .none => [] | .single b => [b] | .set bs => bs
def held (s : B → Bool) (rs : List (Row B)) (b : B) :=
  s b || rs.any (fun y => y.mission.link == some b && y.mission.delivered)
theorem held_iff (s : B → Bool) (rs : List (Row B)) (b : B) :
    held s rs b = true ↔ Available (fun a => s a) (rs.map Row.mission) b := by
  simp [held, Available, List.mem_map]
def unrealisedMembers (s : B → Bool) (_rs : List (Row B)) (k : Link B) :=
  (names k).filter (fun b => !(s b))
omit [DecidableEq B] in
theorem remaining_iff (s : B → Bool) (rs : List (Row B)) (k : Link B) (b : B) :
    b ∈ unrealisedMembers s rs k ↔ b ∈ names k ∧ ¬ s b := by
  simp [unrealisedMembers]
def reason (s : B → Bool) (rs : List (Row B)) (x : Row B) : Disposition B :=
  let d := SelectionBenefitRequired.reason s rs x
  match d with
  | .old .candidate | .old (.waiting _) =>
    if unrealisedMembers s rs x.kind = [] then .benefitRealised (names x.kind) else .old d
  | _ => .old d
def entry (s : B → Bool) (rs : List (Row B)) (x : Row B) : Entry B :=
  ⟨x, reason s rs x, unrealisedMembers s rs x.kind⟩
def dispose (p : LiveField.LiveFieldPublication) (rs : List (Row B)) (s : B → Bool) :=
  (SelectionBenefitRequired.dispose p rs s).map fun xs => xs.map fun x => entry s rs x.1
def tag : Disposition B → ℕ
  | .old (.old .candidate) => 0 | .old (.old .delivered) => 1
  | .old (.old .outOfScope) => 2 | .old (.old .unpinned) => 3
  | .old (.old (.waiting _)) => 4 | .old .noBenefitStated => 5
  | .benefitRealised _ => 6
def tally (xs : List (Entry B)) := ∑ i : Fin 7, xs.countP (fun e => tag e.status == i.val)
theorem total {p : LiveField.LiveFieldPublication} {rs : List (Row B)} {s : B → Bool} {xs : List (Entry B)}
    (h : dispose p rs s = .ok xs) :
    (xs.map (·.row.id)).Perm p.candidates ∧ p.candidates.Nodup ∧ tally xs = p.candidates.length := by
  cases eq : SelectionBenefitRequired.dispose p rs s <;> rw [dispose, eq] at h <;> cases h
  obtain ⟨perm,nd,_⟩ := SelectionBenefitRequired.total eq
  refine ⟨by simpa [List.map_map, Function.comp_def, entry] using perm, nd, ?_⟩
  rw [← perm.length_eq, List.length_map]
  have count (ys : List (Entry B)) : tally ys = ys.length := by
    induction ys with
    | nil => simp [tally]
    | cons x ys ih =>
      have lt : tag x.status < 7 := by
        cases x.status with
        | benefitRealised => simp [tag]
        | old d => cases d with | noBenefitStated => simp [tag] | old a => cases a <;> simp [tag]
      simp only [tally, List.countP_cons, Finset.sum_add_distrib, List.length_cons] at *
      rw [ih]
      congr 1
      rw [Finset.sum_eq_single (⟨_,lt⟩ : Fin 7)]
      · simp
      · intro i _ ne; simp [show tag x.status ≠ i.val from fun e => ne (Fin.ext e.symm)]
      · simp
  exact (count _).trans (List.length_map _)

theorem worthDoing (s : B → Bool) (rs : List (Row B)) (x : Row B) :
    reason s rs x = .old (.old .candidate) ↔ x.pin.isSome ∧ x.mission.inScope = true ∧
      x.mission.delivered = false ∧
      (∃ b ∈ names x.kind, ¬ s b) ∧
      ¬ MissionWaiting (fun a => s a) (rs.map Row.mission) x.mission := by
  have ne : unrealisedMembers s rs x.kind ≠ [] ↔
      ∃ b ∈ names x.kind, ¬ s b := by
    unfold Ne; rw [List.eq_nil_iff_forall_not_mem]; simp [remaining_iff]
  have hn : SelectionMissionField.reason s rs x = .candidate ↔
      x.pin.isSome ∧ x.mission.inScope = true ∧ x.mission.delivered = false ∧
        ¬ MissionWaiting (fun a => s a) (rs.map Row.mission) x.mission := by
    unfold SelectionMissionField.reason
    split_ifs
    · simp_all
    · simp_all
    · simp_all
    · have hp : x.pin.isSome := by cases h : x.pin <;> simp [h] at *
      simp only [hp, true_and]
      split <;> rename_i eq
      · have h := List.find?_some eq
        have m := List.mem_of_find?_eq_some eq
        simp [MissionWaiting, WaitingOn, Available, List.mem_map] at *
        aesop
      · have h := List.find?_eq_none.mp eq
        simp [MissionWaiting, WaitingOn, Available, List.mem_map] at *
        aesop
  have hc : reason s rs x = .old (.old .candidate) ↔
      SelectionMissionField.reason s rs x = .candidate ∧ unrealisedMembers s rs x.kind ≠ [] := by
    unfold reason SelectionBenefitRequired.reason
    cases e : SelectionMissionField.reason s rs x <;> simp [SelectionBenefitRequired.revise]
    all_goals try split_ifs
    all_goals simp_all [names, unrealisedMembers]
  rw [hc,hn,ne]; tauto

theorem onlyNamed (s : B → Bool) (rs : List (Row B)) (x : Row B)
    (h : reason s rs x ≠ .old (.old .candidate)) :
    (reason s rs x = .old (.old .unpinned) ∧ x.pin = none) ∨
    (reason s rs x = .old (.old .delivered) ∧ x.mission.delivered = true) ∨
    (reason s rs x = .old (.old .outOfScope) ∧ x.mission.inScope = false) ∨
    (reason s rs x = .old .noBenefitStated ∧ x.kind = .none) ∨
    (reason s rs x = .benefitRealised (names x.kind) ∧
      ∀ b ∈ names x.kind, s b) ∨
    ∃ b, reason s rs x = .old (.old (.waiting b)) ∧ WaitingOn (fun a => s a) (rs.map Row.mission) x.mission b := by
  have named := SelectionBenefitRequired.onlyNamed s rs x
  unfold reason at h ⊢
  cases e : SelectionBenefitRequired.reason s rs x with
  | noBenefitStated => simp [e] at named; simp [named]
  | old d =>
    cases d <;> simp [e] at named <;> try simp [named]
    all_goals split_ifs at h ⊢ <;> try contradiction
    all_goals simp_all [unrealisedMembers]

/-- Marking another row delivered preserves the reason unless it newly
satisfies a need. This applies to every link kind. -/
theorem deliveryPreserves (s : B → Bool) (pre post : List (Row B)) (m x : Row B)
    (needs : ∀ b ∈ x.mission.needs, m.mission.link = some b → held s (pre ++ m :: post) b = true) :
    reason s (pre ++ {m with mission := deliver m.mission} :: post) x =
      reason s (pre ++ m :: post) x := by
  let updated := pre ++ {m with mission := deliver m.mission} :: post
  let old := pre ++ m :: post
  have same (b : B) (hb : b ∈ x.mission.needs) : held s updated b = held s old b := by
    by_cases link : m.mission.link = some b
    · rw [show held s old b = true from needs b hb link]
      simp [held, updated, deliver, List.any_append, link]
    · simp [held, updated, old, deliver, List.any_append, show (m.mission.link == some b) = false from beq_eq_false_iff_ne.mpr link]
  have equal (xs : List B) (sub : xs ⊆ x.mission.needs) :
      xs.find? (fun b => !(held s updated b)) = xs.find? (fun b => !(held s old b)) := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.find?_cons,List.find?_cons,same b (sub List.mem_cons_self),
        ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
  have eq := equal x.mission.needs (fun _ h => h)
  unfold reason SelectionBenefitRequired.reason SelectionMissionField.reason
  unfold held updated old at eq
  rw [eq]
  rfl

theorem deliveryKeepsCandidate (s : B → Bool) (pre post : List (Row B)) (m x : Row B)
    (before : reason s (pre ++ m :: post) x = .old (.old .candidate)) :
    reason s (pre ++ {m with mission := deliver m.mission} :: post) x = .old (.old .candidate) := by
  rw [deliveryPreserves _ _ _ _ _ _ , before]
  intro b hb _
  exact (held_iff _ _ _).mpr (SelectionMissionNeeds.available ((worthDoing _ _ _).mp before).2.2.2.2 hb)

def intake (xs : List (Entry B)) : Ledger B :=
  xs.filterMap fun e => match e.status with | .old (.old d) => some (e.row,d) | _ => none
namespace Example
open SelectionMissionField.Example (pub rs a b c d pin row)
open SelectionMissionReading.Example (empty quiet absent)
open SelectionFieldReading.Example (code)
open SelectionCandidateReading SelectionCascadeTrial SelectionBenefitScore
def e := row "e" (some 4) (.single "x") [] true
def f := row "f" (some 5) (.single "x")
def roster := [d,c,e,a,b,f]
def pub' : LiveField.LiveFieldPublication :=
  {pub with candidates := pub.candidates ++ ["f"], sources := pub.sources ++ [("f",pin)]}
def stated (b : String) := b == "x"
def account : List (Entry String) :=
  [⟨a,.benefitRealised ["x"],[]⟩,⟨b,.old .noBenefitStated,[]⟩,
   ⟨c,.old (.old .candidate),["y","z"]⟩,⟨d,.old .noBenefitStated,[]⟩,
   ⟨e,.old (.old .delivered),[]⟩,⟨f,.benefitRealised ["x"],[]⟩]
theorem disposed : dispose pub' roster stated = .ok account := by
  simp only [dispose, SelectionBenefitRequired.dispose, SelectionMissionField.dispose,
    SelectionMissionField.ids, SelectionMissionField.sorted, pub', pub, roster, a,b,c,d,e,f,SelectionMissionField.Example.row,
    Row.id, List.map_cons, List.map_nil, List.insertionSort, List.foldr_cons, List.foldr_nil,
    List.orderedInsert, String.le_iff_toList_le, List.cons_append, List.nil_append]
  rfl
theorem sharedKind :
    reason (fun _ => false) roster e = .old (.old .delivered) ∧
    reason (fun _ => false) roster a = .old (.old .candidate) ∧
    reason (fun _ => false) roster f = .old (.old .candidate) ∧
    held (fun _ => false) roster "x" = true :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem partialSet : (entry (· == "y") roster c).status = .old (.old .candidate) ∧
    (entry (· == "y") roster c).remaining = ["z"] := ⟨rfl,rfl⟩
abbrev ledger := intake account
def facts' := facts ledger
def field' := field ledger
theorem profilesNow : field' = [⟨1,1⟩] ∧ profiles code facts' field' = [[0]] := by
  refine ⟨rfl, ?_⟩
  rw [profiles, show field'.map (profile code facts') = [[0]] by decide +kernel]
  simp
theorem shape : rows code facts' field' = rows code SelectionBenefitRequired.Example.f SelectionBenefitRequired.Example.xs := by
  rw [rows,rows,raw,raw,profilesNow.2,SelectionBenefitRequired.Example.profilesNow.2.2]
def m := SelectionMissionEvidence.missionMenu empty quiet R1ThreeAxesWitness.pendingReading absent ledger (fun _ : Fin 1 => policy)
  1 R20Step.outerExampleRelation pref
def keys : SelectionDecision.Keying m := ⟨SelectionDecision.code, fun _ _ _ _ => rfl⟩
theorem scoreNow : pick m 0 = some 1 ∧ SelectionCascadeTrial.score m 0 = some (.ok SelectionBenefitRequired.Example.G) :=
  SelectionBenefitRequired.Example.scoreNow
theorem cost : work code facts' field' = 24 := by
  have n : (rows code facts' field').length = 1 := by
    rw [shape]; simpa using congrArg List.length SelectionBenefitRequired.Example.shape
  have h : SelectionBudget.longest code = 2 := le_antisymm (Finset.sup_le fun x _ => by cases x <;> decide)
    (Finset.le_sup (f := fun x => (code.steps x).length) (Finset.mem_univ SelectionPattern.findOutBeforeBuilding))
  rw [work, constructionWork, profilesNow.2, n, h]; rfl
theorem decision (β : PolicyTemperature) (stopG : ℝ) (h : SelectionBenefitRequired.Example.G < stopG) :
    SelectionDecision.run m keys (Habit.uniform _) β stopG none =
      .ok (.chosen (SelectionDecision.key m keys 0) {0} {SelectionDecision.key m keys 0} none) := by
  classical
  have ok : Admitted m := fun i => by fin_cases i; exact ⟨_,scoreNow.2⟩
  have win : SelectionDecision.eligible m stopG 0 := ⟨by rw [scoreNow.1]; rfl, _, scoreNow.2, h⟩
  rw [SelectionDecision.run, dif_neg (by decide), dif_pos ok]
  have ht : SelectionDecision.tied m keys ok (Habit.uniform _) β stopG = {SelectionDecision.key m keys 0} := by
    have best : SelectionDecision.best m ok (Habit.uniform _) β stopG 0 :=
      ⟨win, fun i _ => by fin_cases i; exact le_rfl⟩
    rw [SelectionDecision.tied, Finset.univ_unique, Finset.filter_singleton,
      if_pos (show SelectionDecision.best m ok (Habit.uniform _) β stopG default from best), Finset.image_singleton]
    rfl
  have hg : SelectionDecision.group m keys (SelectionDecision.key m keys 0) = {0} := by
    ext i; fin_cases i; simp [SelectionDecision.group]
  simp [SelectionDecision.decide, show m.field ≠ [] from by change field' ≠ []; rw [profilesNow.1]; simp,
    show ∃ i, SelectionDecision.eligible m stopG i from ⟨0,win⟩, ht, SelectionDecision.drawAt, hg]
end Example
end
end DarkTower.WarMachine.SelectionBenefitUnrealised
