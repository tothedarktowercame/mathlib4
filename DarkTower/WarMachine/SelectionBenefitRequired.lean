import DarkTower.WarMachine.SelectionCandidateReading
import DarkTower.WarMachine.SelectionMissionEvidence
/-!
A published mission must name a benefit to enter the candidate field.
Keep the full account, checking for a missing benefit after scope and before
waiting. The old absent-link score remains available outside this intake rule.
-/
namespace DarkTower.WarMachine.SelectionBenefitRequired
open SelectionMissionField SelectionMissionReading SelectionMissionNeeds
open SelectionGOverCascades DarkTower.AIF PolicyPrecision
noncomputable section
variable {B : Type} [DecidableEq B]
inductive Disposition (B : Type) where
  | old (d : SelectionMissionField.Disposition B)
  | noBenefitStated
  deriving DecidableEq
abbrev Account (B : Type) := List (Row B × Disposition B)
def revise (x : Row B) (d : SelectionMissionField.Disposition B) : Disposition B :=
  match d with
  | .candidate | .waiting _ => if x.kind = .none then .noBenefitStated else .old d
  | _ => .old d
def reason (s : B → Bool) (rs : List (Row B)) (x : Row B) :=
  revise x (SelectionMissionField.reason s rs x)
def dispose (p : LiveField.LiveFieldPublication) (rs : List (Row B)) (s : B → Bool) :=
  (SelectionMissionField.dispose p rs s).map fun xs => xs.map fun x => (x.1, revise x.1 x.2)
def tally (xs : Account B) :=
  xs.countP (·.2 == .old .candidate) + xs.countP (·.2 == .old .delivered) +
    xs.countP (·.2 == .old .outOfScope) + xs.countP (·.2 == .old .unpinned) +
    xs.countP (fun x => match x.2 with | .old (.waiting _) => true | _ => false) +
    xs.countP (·.2 == .noBenefitStated)
theorem total {p : LiveField.LiveFieldPublication} {rs : List (Row B)} {s : B → Bool} {xs : Account B}
    (h : dispose p rs s = .ok xs) :
    (xs.map (fun x => x.1.id)).Perm p.candidates ∧ p.candidates.Nodup ∧ tally xs = p.candidates.length := by
  cases eq : SelectionMissionField.dispose p rs s <;> rw [dispose, eq] at h <;> cases h
  rename_i ys
  obtain ⟨perm,nd,_⟩ := SelectionMissionField.total eq
  refine ⟨by simpa [List.map_map, Function.comp_def] using perm, nd, ?_⟩
  rw [← perm.length_eq, List.length_map]
  have count (zs : Account B) : tally zs = zs.length := by
    induction zs with
    | nil => simp [tally]
    | cons x zs ih =>
      simp only [tally, List.countP_cons, List.length_cons] at *
      cases x.2 with
      | old d => cases d <;> simp only [beq_iff_eq, Disposition.old.injEq, reduceCtorEq, if_true, if_false, Nat.add_zero] <;> omega
      | noBenefitStated => simp only [beq_iff_eq, reduceCtorEq, if_true, if_false, Nat.add_zero]; omega
  exact (count _).trans (List.length_map _)
theorem onlyNamed (s : B → Bool) (rs : List (Row B)) (x : Row B)
    (h : reason s rs x ≠ .old .candidate) :
    (reason s rs x = .old .unpinned ∧ x.pin = none) ∨
    (reason s rs x = .old .delivered ∧ x.mission.delivered = true) ∨
    (reason s rs x = .old .outOfScope ∧ x.mission.inScope = false) ∨
    (reason s rs x = .noBenefitStated ∧ x.kind = .none) ∨
    ∃ b, reason s rs x = .old (.waiting b) ∧ WaitingOn (fun a => s a) (rs.map Row.mission) x.mission b := by
  have named := SelectionMissionField.onlyNamed s rs x
  unfold reason at h ⊢
  cases e : SelectionMissionField.reason s rs x <;> simp [e, revise] at h named ⊢
  all_goals try split_ifs
  all_goals simp_all
def intake (xs : Account B) : Ledger B :=
  xs.filterMap fun x => match x.2 with | .old d => some (x.1,d) | _ => none
theorem linkedCandidates {p : LiveField.LiveFieldPublication} {rs : List (Row B)} {s : B → Bool}
    {xs : Account B} (h : dispose p rs s = .ok xs) (a : R20Step.Candidate) (ha : a ∈ field (intake xs)) :
    kind (intake xs) a.target ≠ .none := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (show (atTarget (intake xs) a.target).isSome from by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp [atTarget,target])
  have mem := (fieldComplete _ x).mpr ⟨a,ha,hx⟩
  cases eq : SelectionMissionField.dispose p rs s <;> rw [dispose,eq] at h <;> cases h
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨r,d⟩ := y
  cases d <;> simp [revise] at he
  all_goals split_ifs at he
  all_goals simp_all [kind]

theorem noUnlinkedScore {p : LiveField.LiveFieldPublication} {rs : List (Row B)} {s : B → Bool}
    {xs : Account B} (h : dispose p rs s = .ok xs) (a : R20Step.Candidate) (ha : a ∈ field (intake xs))
    {O : Type} (store : B → Option (R1ThreeAxes.Belief R1ThreeAxes.BenefitState)) (obs : B → List O)
    (A : Holes.ProbabilityKernel R1ThreeAxes.BenefitState O) (promised : B → Bool) :
    (menuInputs store obs A promised (intake xs)).1 a.target ≠ none ∧
    ∀ r, readAt store obs A promised (kind (intake xs) a.target) = .ok r →
      r.origin ≠ .unlinked ∧ r.belief.isSome := by
  have ne := linkedCandidates h a ha
  unfold menuInputs
  cases e : kind (intake xs) a.target
  · exact False.elim (ne e)
  · refine ⟨by simp [key, e], ?_⟩
    intro r hr
    simp only [readAt] at hr
    split at hr <;> try contradiction
    split at hr
    · cases hr; split <;> simp
    · split at hr <;> cases hr; simp
  · exact ⟨by simp [key, e], fun _ hr => by cases hr; simp⟩
namespace Example
open SelectionMissionField.Example (pub rs s a b c d e)
open SelectionMissionReading.Example (empty quiet absent)
open SelectionFieldReading.Example (code)
open SelectionFieldReading (label component cite)
open SelectionCandidateReading SelectionCascadeTrial SelectionBenefitScore SelectionR1
def account : Account String := [(a,.old .candidate),(b,.noBenefitStated),(c,.old .candidate),
  (d,.noBenefitStated),(e,.old .delivered)]
theorem disposed : dispose pub rs s = .ok account := by
  rw [dispose, SelectionMissionField.Example.disposed]; rfl
abbrev ledger := intake account
def f := facts ledger
def xs := field ledger
theorem profilesNow : xs = [⟨1,1⟩,⟨2,1⟩] ∧ xs.map (profile code f) = [[0],[0]] ∧
    profiles code f xs = [[0]] := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  rw [profiles, show xs.map (profile code f) = [[0],[0]] by decide +kernel]
  simp
theorem shape : (rows code f xs).map (fun c => c.units.image (·.pattern)) = [{0}] := by
  rw [rows, raw, profilesNow.2.2]
  simp +decide [readingOf,pieces,code,label,component,cite,CascadeSpec.allReadingCascades,
    CascadeSpec.readingCascades, CascadeSpec.readingFactsB, CascadeSpec.rawReadingCascades,
    CascadeSpec.supportedUnits, CascadeSpec.fragmentUnitsAux, CascadeSpec.unitsAt, CascadeSpec.unitsAtAux,
    CascadeSpec.alternatives, CascadeSpec.cascadeOfUnits?, CascadeSpec.directedEdges, CascadeSpec.adjacentFragments,
    CascadeSpec.overlapPairs, CascadeSpec.readingFragment]
  exact ⟨_, SelectionFieldReading.Example.twice _ _ rfl, by simp⟩
theorem compiled : (rows code f xs).map (SelectionStepLists.compile code) = [.ok policy] := by
  obtain ⟨z, zs, hz, e, tail⟩ := List.map_eq_cons_iff.mp shape
  rw [List.map_eq_nil_iff.mp tail] at hz
  rw [hz, List.map_singleton]
  have ok : z.units.toList.find? (fun u => (code.pattern u.pattern).isNone) = none := by
    apply List.find?_eq_none.mpr
    intro u hu
    have hh := Finset.mem_image_of_mem (fun x => x.pattern) (Finset.mem_toList.mp hu)
    rw [e] at hh
    simp [code, Finset.mem_singleton.mp hh]
  simp only [SelectionStepLists.compile, SelectionPolicyConstruction.compile, SelectionStepLists.base,
    ok, SelectionPolicyConstruction.patterns, e]; rfl
def m := SelectionMissionEvidence.missionMenu empty quiet R1ThreeAxesWitness.pendingReading absent ledger (fun _ : Fin 1 => policy)
  1 R20Step.outerExampleRelation pref
def keys : SelectionDecision.Keying m := ⟨SelectionDecision.code, fun _ _ _ _ => rfl⟩
def G := riskTwo (3/5) (11/23) (1/23) - 1/4
theorem scoreNow : pick m 0 = some 1 ∧ SelectionCascadeTrial.score m 0 = some (.ok G) := by
  refine ⟨rfl, ?_⟩
  unfold SelectionCascadeTrial.score SelectionCascadeTrial.row
  rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
  change some (benefitScore policy {SelectionToken.ready} (belowMass R1ThreeAxesWitness.uniform)
    _ _ .focused 1 pref) = _
  rw [SelectionBenefitScore.score, priorQ]; rfl
theorem cost : work code f xs = 42 := by
  have n : (rows code f xs).length = 1 := by simpa using congrArg List.length shape
  have h : SelectionBudget.longest code = 2 := le_antisymm (Finset.sup_le fun x _ => by cases x <;> decide)
    (Finset.le_sup (f := fun x => (code.steps x).length) (Finset.mem_univ SelectionPattern.findOutBeforeBuilding))
  rw [work, constructionWork, profilesNow.2.2, n, h]; rfl
theorem decision (β : PolicyTemperature) (stopG : ℝ) (h : G < stopG) :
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
  simp [SelectionDecision.decide, show m.field ≠ [] from by change xs ≠ []; rw [profilesNow.1]; simp,
    show ∃ i, SelectionDecision.eligible m stopG i from ⟨0,win⟩, ht, SelectionDecision.drawAt, hg]
def alone : Account String := [(b,.noBenefitStated)]
def vacant := SelectionMissionEvidence.missionMenu empty quiet R1ThreeAxesWitness.pendingReading absent (intake alone)
  (fun _ : Fin 0 => policy) 1 R20Step.outerExampleRelation pref
theorem control (β : PolicyTemperature) (stopG : ℝ) :
    dispose {pub with candidates := ["b"]} [b] s = .ok alone ∧
    field (intake alone) = [] ∧
    SelectionDecision.run vacant ⟨SelectionDecision.code, fun _ _ _ _ => rfl⟩
      (Habit.uniform _) β stopG none = .ok .abstainEmptyField := by
  refine ⟨rfl,rfl,?_⟩
  rw [SelectionDecision.empty, if_pos (show vacant.field = [] from rfl)]
end Example
end
end DarkTower.WarMachine.SelectionBenefitRequired
