import DarkTower.WarMachine.SelectionExpandedExplanation
import DarkTower.WarMachine.SelectionFeasibilityCore
/-!
Publication, candidate-local decoder conflicts and the empty-chain score precede the
expanded run. The state slice and its provenance are inputs. Only the last
stage needs a live input. The five pattern mappings are fixed and the rank
and gate keys are computed from the current ledger.
-/
namespace DarkTower.WarMachine.SelectionRunRecord
open SelectionMissionField (Row Ledger Link field facts rankKey)
open SelectionBenefitUnrealised (Entry intake)
open SelectionMissionEvidence (Lookup)
open SelectionBenefitObservations (Record State decode sources table bad)
open SelectionGOverCascades SelectionStepLists SelectionCandidateReading
open SelectionFieldReading.Example (lib)
open DarkTower.AIF Carriers PolicyPrecision
open R20Step (Target)
open scoped Classical
noncomputable section
structure Raw where
  pub : LiveField.LiveFieldPublication
  roster : List (Row String)
  stated : String → Bool
  records : List (Record String)
  slice : String × ℕ
  unread : ℕ
  store : String → Option (R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
  promised : String → Bool
  A : ProbabilityKernel R1ThreeAxes.BenefitState Bool
  focus : Target
  /-- Recorded relation to the focus, keyed by stable mission id. -/
  rel : String → R20Step.TargetRelation
  C : Fin 1 → ProbabilityKernel Unit CTauClassPreference.EndingClass
  β : PolicyTemperature
  draw : Option SelectionDraw.Draw
  budget : ℕ
  /-- Undated, adequate typing evidence, indexed by mission. -/
  pending : String → Bool := fun _ => false
  /-- Chance of useful unattended work, keyed by stable mission id. -/
  feasible : String → SelectionLumped.Chance := fun _ => SelectionLumped.certainChance
abbrev Account := List (Entry String)
abbrev Evidence := LiveField.LiveFieldPublication × List (String × Option LiveField.SourcePin)
abbrev Conflict := String × String × ℕ × List State
abbrev Context := Evidence × (String × ℕ) × Account × List ℕ × List Conflict
abbrev Contributors := List (String × List String)
inductive RunRecord where
  | savedBeliefRefusal (input : Evidence) (id : String)
  | publication (input : Evidence) (why : SelectionMissionField.Refusal)
  | decoder (ctx : Context) (why : Conflict)
  | stop (ctx : Context) (supports : List (CascadeSpec.PatternId × ℕ))
      (profiles : List (List CascadeSpec.PatternId × List Target)) (original added budget : ℕ)
      (why : CascadeCoApplyG.Refusal)
  | finished {n p : ℕ} (slice : String × ℕ) (ignoredConflicts : List Conflict)
      (contributors : Contributors) (unread : ℕ) (record : SelectionExpandedExplanation.Explanation String n p)
variable (r : Raw) (a : Account)
def evidence : Evidence := (r.pub,r.roster.map fun x => (x.id,x.pin))
def dispose := SelectionBenefitUnrealised.dispose r.pub r.roster r.stated
def names : Link String → List String
  | .single b => [b] | .set bs => bs | .none => []

/-- Project matching events onto one mission before taking the latest state.
A dated record takes precedence over an undated typing, even when it reports
a move out of started. Without a dated record, typing supplies one report. -/
def own (x : Row String) :=
  (r.records.filter fun z => z.mission == x.id && z.about.any (· ∈ names x.kind)).map
    fun z => {z with about := [x.id]}

def reports (x : Row String) :=
  if (own r x).isEmpty then
    if r.pending x.id && !(names x.kind).isEmpty then [true] else []
  else (decode (own r x) x.id).toOption.getD []

def obs (id : String) := ((r.roster.find? (·.id == id)).map (reports r)).getD []
open SelectionBenefitObservations (active peak ids event check)

theorem ownTable (x : Row String) (b : String) (h : x.kind = .single b) :
    table (own r x) x.id = (table r.records b).filter (·.1 = x.id) := by
  ext e
  simp [table,own,h,names,event]
  grind

theorem ownActive (x : Row String) (b : String) (h : x.kind = .single b) :
    active (table (own r x) x.id) = (active (table r.records b)).filter (· = x.id) := by
  rw [ownTable r x b h]
  ext m
  by_cases eq : m = x.id
  · subst m
    simp [active,ids,peak,Finset.filter_filter]
  · simp [active,eq]

theorem sameReports (x : Row String) (b : String) (h : x.kind = .single b)
    (noneSaved : r.pending x.id = false) (ok : (bad (table r.records b)).sort.head? = none)
    (alone : ∀ m ∈ active (table r.records b), m = x.id) :
    reports r x = (decode r.records b).toOption.getD [] := by
  have localOk : (bad (table (own r x) x.id)).sort.head? = none := by
    have sub : bad (table (own r x) x.id) ⊆ bad (table r.records b) := by
      rw [ownTable r x b h]
      simp only [bad,Finset.subset_iff,Finset.mem_image,Finset.mem_filter,decide_eq_true_eq]
      rintro _ ⟨e,⟨⟨he,_⟩,z,⟨hz,_⟩,rest⟩,rfl⟩
      exact ⟨e,⟨he,z,hz,rest⟩,rfl⟩
    rw [List.head?_eq_none_iff,← List.length_eq_zero_iff,Finset.length_sort] at ok ⊢
    exact Nat.eq_zero_of_le_zero ((Finset.card_le_card sub).trans_eq ok)
  have eq := ownActive r x b h
  rw [Finset.filter_true_of_mem alone] at eq
  unfold reports decode sources check
  simp only [ok,localOk,Except.map,Except.toOption,Option.getD_some,eq]
  split
  · rename_i empty
    have e := List.isEmpty_iff.mp empty
    have zero : active (table r.records b) = ∅ := by rw [← eq,e]; simp [active,table]
    simp [noneSaved,zero]
  · rfl

theorem sameReading (x : Row String) (b : String) (h : x.kind = .single b)
    (found : r.roster.find? (·.id == x.id) = some x) (noneSaved : r.pending x.id = false)
    (ok : (bad (table r.records b)).sort.head? = none)
    (alone : ∀ m ∈ active (table r.records b), m = x.id)
    (stored : r.store x.id = r.store b) (required : r.promised x.id = r.promised b) :
    (SelectionMissionEvidence.readFor r.store (obs r) r.A r.promised x.id (.single b)).toOption =
      (SelectionMissionReading.readAt r.store (fun k => (decode r.records k).toOption.getD [])
        r.A r.promised (.single b)).toOption := by
  apply SelectionMissionEvidence.sameRead _ _ _ _ _ _ _ _ _ stored _ required
  rw [obs,found]
  exact sameReports r x b h noneSaved ok alone

theorem oneReport (x : Row String) : (reports r x).length ≤ 1 := by
  unfold reports
  split
  · split <;> decide
  · cases h : decode (own r x) x.id with
    | error => exact Nat.zero_le _
    | ok xs =>
      have sub : ids (table (own r x) x.id) ⊆ {x.id} := by
        intro id hi
        simp [ids,table,own,event] at hi
        grind
      exact (SelectionBenefitObservations.atMostOne _ _ h).trans (by simpa using Finset.card_le_card sub)

def contributors : Contributors := (SelectionMissionField.candidates (intake a)).map fun x =>
  (x.id,(obs r x.id).map fun _ => x.id)

def conflicts (b : String) : List Conflict :=
  (bad (table r.records b)).sort.map fun k =>
    let (m,t) := ofLex k
    (b,m,t,[State.started,.backlog,.notInRun,.completed].filter fun s => decide ((m,t,s) ∈ table r.records b))
/-- In mission order, name the first benefit whose own records disagree here.
If the disagreement is only across benefits, name the first one mentioned
at this time. The projected events ensure a mention exists. -/
def conflictLabel (x : Row String) (t : ℕ) : String :=
  match (names x.kind).find? fun b => toLex (x.id,t) ∈ bad (table r.records b) with
  | some b => b
  | none => ((names x.kind).find? fun b =>
      r.records.any fun z => z.mission == x.id && z.at == t && b ∈ z.about).getD x.id

def relevant (x : Row String) : List Conflict :=
  (bad (table (own r x) x.id)).sort.map fun k =>
    let (m,t) := ofLex k
    (conflictLabel r x t,m,t,[State.started,.backlog,.notInRun,.completed].filter
      fun s => decide ((m,t,s) ∈ table (own r x) x.id))

theorem relevantLabel (x : Row String) {c : Conflict} (h : c ∈ relevant r x) :
    c.1 ∈ names x.kind ∧ ∃ z ∈ r.records, z.mission = x.id ∧ z.at = c.2.2.1 ∧ c.1 ∈ z.about := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  rw [Finset.mem_sort] at hk
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hk
  have present := (Finset.mem_filter.mp he).1
  simp [table,own,event] at present
  obtain ⟨z,⟨hz,hm,b,hb,hn⟩,rfl⟩ := present
  change conflictLabel r x z.at ∈ names x.kind ∧
    ∃ w ∈ r.records, w.mission = x.id ∧ w.at = z.at ∧ conflictLabel r x z.at ∈ w.about
  unfold conflictLabel
  split
  · rename_i ownEq
    have badKey := List.find?_some ownEq
    simp [bad,table,event] at badKey
    obtain ⟨w,⟨⟨hw,ha⟩,eq⟩,_⟩ := badKey
    exact ⟨List.mem_of_find?_eq_some ownEq,w,hw,eq.1,eq.2,ha⟩
  · let mentions := fun b => r.records.any fun w => w.mission == x.id && w.at == z.at && b ∈ w.about
    change ((names x.kind).find? mentions).getD x.id ∈ names x.kind ∧
      ∃ w ∈ r.records, w.mission = x.id ∧ w.at = z.at ∧ ((names x.kind).find? mentions).getD x.id ∈ w.about
    cases eq : (names x.kind).find? mentions with
    | none =>
      have yes : mentions b = true := by simp [mentions]; exact ⟨z,hz,⟨hm,rfl⟩,hb⟩
      exact (List.find?_eq_none.mp eq b hn yes).elim
    | some a =>
      exact ⟨List.mem_of_find?_eq_some eq,by simpa [mentions,and_assoc] using List.find?_some eq⟩

theorem relevantConflict (x : Row String) {c : Conflict} (h : c ∈ relevant r x)
    (ownBad : ∃ b ∈ names x.kind, toLex (x.id,c.2.2.1) ∈ bad (table r.records b)) :
    toLex (x.id,c.2.2.1) ∈ bad (table r.records c.1) := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,hb,hk⟩ := ownBad
  change toLex (x.id,(ofLex k).2) ∈ bad (table r.records (conflictLabel r x (ofLex k).2))
  unfold conflictLabel
  split
  · rename_i eq
    simpa using List.find?_some eq
  · rename_i eq
    exact (List.find?_eq_none.mp eq b hb (decide_eq_true hk)).elim

theorem singleLabel (x : Row String) {b : String} (link : x.kind = .single b)
    {c : Conflict} (h : c ∈ relevant r x) : c.1 = b := by
  simpa [link,names] using (relevantLabel r x h).1

theorem relevantEmpty (x : Row String) :
    (relevant r x).isEmpty = ((bad (table (own r x) x.id)).sort.map fun k =>
      let (m,t) := ofLex k
      ((names x.kind).headD x.id,m,t,[State.started,.backlog,.notInRun,.completed].filter
        fun s => decide ((m,t,s) ∈ table (own r x) x.id))).isEmpty := by
  simp [relevant]

def ignored := ((r.records.flatMap (·.about)).dedup.flatMap (conflicts r)).filter fun c =>
  !(SelectionMissionField.candidates (intake a)).any fun x => x.id == c.2.1 && c.1 ∈ names x.kind
def failure := ((SelectionMissionField.candidates (intake a)).flatMap (relevant r)).head?
def context : Context := (evidence r,r.slice,a,SelectionExplanation.counts a,ignored r a)
def code : StepCode lib :=
  { SelectionFieldReading.Example.code with steps := fun p => match p with
    | .findOutBeforeBuilding => findOut (fun t => (facts (intake a) t).giraffe) (rankKey (intake a))
    | .servesAWay => [.gate fun c => (facts (intake a) c.target).placedWork]
    | p => SelectionFieldReading.Example.steps p }
abbrev cs := rows (code a) (facts (intake a)) (field (intake a))
abbrev Index := Fin (cs a).length
def pol (i : Index a) : SelectionPolicy :=
  let ps := SelectionPolicyConstruction.patterns (base (code a)) ((cs a).get i)
  ⟨ps,ps.flatMap (code a).steps⟩
/-- The menu still takes a focus number. The priority file supplies each
mission's own relation, so the lookup ignores that number. -/
def numbered : Target → Target → R20Step.TargetRelation := fun _ t =>
  ((SelectionMissionField.atTarget (intake a) t).map fun x => r.rel x.id).getD (.other 0)

theorem missingTarget (f t : Target) (h : SelectionMissionField.atTarget (intake a) t = none) :
    numbered r a f t = .other 0 := by simp [numbered,h]

def numberedChance (t : Target) : SelectionLumped.Chance :=
  ((SelectionMissionField.atTarget (intake a) t).map fun x => r.feasible x.id).getD SelectionLumped.certainChance
theorem certainNumbered (h : ∀ id, r.feasible id = SelectionLumped.certainChance) :
    numberedChance r a = fun _ => SelectionLumped.certainChance := by
  funext t
  unfold numberedChance
  cases SelectionMissionField.atTarget (intake a) t <;> simp [h]

def menu := SelectionMissionEvidence.missionMenu r.store (obs r) r.A r.promised (intake a) (pol a) r.focus (numbered r a) r.C (numberedChance r a)
theorem ending (c : R20Step.Candidate) (x : Row String)
    (h : SelectionMissionField.atTarget (intake a) c.target = some x) :
    pickEnding (menu r a).focus (menu r a).rel (some c) =
      (CTauClassPreference.scorerClass (r.rel x.id)).getD .notYetEvaluated := by
  simp [pickEnding,R15StrategicTarget.outcomeClass,menu,SelectionMissionEvidence.missionMenu,numbered,h]

theorem sameEnding (s : Raw) (b : Account) (c d : R20Step.Candidate) (x y : Row String)
    (hx : SelectionMissionField.atTarget (intake a) c.target = some x)
    (hy : SelectionMissionField.atTarget (intake b) d.target = some y)
    (id : x.id = y.id) (rel : r.rel = s.rel) :
    pickEnding (menu r a).focus (menu r a).rel (some c) =
      pickEnding (menu s b).focus (menu s b).rel (some d) := by
  rw [ending _ _ _ _ hx, ending _ _ _ _ hy, id, rel]

theorem reordered (rs : List (Row String)) (h : r.roster.Perm rs) (ha : dispose r = .ok a)
    (c : R20Step.Candidate) :
    let s := {r with roster := rs}
    dispose s = .ok a ∧ pickEnding (menu r a).focus (menu r a).rel (some c) =
      pickEnding (menu s a).focus (menu s a).rel (some c) := by
  refine ⟨?_,rfl⟩
  have any (p : Row String → Bool) : rs.any p = r.roster.any p := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,h.mem_iff]
  simp only [dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
    SelectionMissionField.orderFree r.stated (List.Perm.refl r.pub.candidates) rfl h.symm,
    SelectionBenefitUnrealised.entry,SelectionBenefitUnrealised.reason,SelectionBenefitRequired.reason,
    SelectionMissionField.reason,SelectionBenefitUnrealised.unrealisedMembers,any]
  exact ha

def full : SelectionBoundedChoice.Full (code a) (facts (intake a)) (field (intake a)) (Lookup String) := by
  refine ⟨rfl,fun _ p _ => by cases p <;> exact List.cons_ne_nil _ _,menu r a,rfl,rfl,?_,?_⟩
  · intro i
    let c := (cs a).get i
    obtain ⟨_,_,h⟩ := commonWitness _ _ _ c (List.get_mem _ i)
    have ok : c.units.toList.find? (fun u => ((code a).pattern u.pattern).isNone) = none := by
      apply List.find?_eq_none.mpr
      intro u hu
      obtain ⟨p,hp,_⟩ := h u (Finset.mem_toList.mp hu)
      simp [hp]
    change compile (code a) c = .ok (pol a i)
    rw [compile,SelectionPolicyConstruction.compile,show c.units.toList.find?
      (fun u => ((base (code a)).pattern u.pattern).isNone) = none from ok]
    rfl
  · refine ⟨SelectionDecision.code,fun i j _ h => ?_⟩
    have inj : Function.Injective SelectionDecision.tag := by intro x y; cases x <;> cases y <;> simp [SelectionDecision.tag]
    have eq := List.map_injective_iff.mpr inj h
    exact congrArg (fun ps => SelectionPolicy.mk ps (ps.flatMap (code a).steps)) eq
def input (h : dispose r = .ok a) (g : ℝ) : SelectionExplanation.Input String Bool lib (cs a).length :=
  ⟨r.pub,r.roster,r.stated,a,h,code a,full r a,r.store,obs r,r.A,r.promised,rfl,rfl,
    Habit.uniform _,r.β,g,r.draw,r.budget⟩
def stop := SelectionLiveInputs.stopScore (facts (intake a)) 1 r.C
def stopped (d : CascadeCoApplyG.Refusal) : RunRecord :=
  let f := facts (intake a)
  let xs := field (intake a)
  let supports := (code a).order.filterMap fun i => ((code a).pattern i).map fun p =>
    (i, SelectionFieldReading.support f xs p)
  let groups := (profiles (code a) f xs).map fun ps =>
    (ps,(xs.filter fun c => profile (code a) f c == ps).map (·.target))
  .stop (context r a) supports groups (SelectionBoundedChoice.work (code a) f xs)
    ((SelectionSurvivors.pairs (menu r a)).length * (SelectionBudget.longest (code a) * lib.card * xs.length + lib.card))
    r.budget d
def finish (x : SelectionExplanation.Input String Bool lib (cs a).length) :=
  RunRecord.finished r.slice (ignored r a) (contributors r a) r.unread (SelectionExpandedExplanation.explain x)
def run : RunRecord :=
  match h : dispose r with
  | .error d => .publication (evidence r) d
  | .ok a => match failure r a with
    | some c => .decoder (context r a) c
    | none => match stop r a with
      | .error d => stopped r a d
      | .ok g => finish r a (input r a h g)
def Valid (w : RunRecord) : Prop :=
  (∃ d, dispose r = .error d ∧ w = .publication (evidence r) d) ∨
  ∃ a, ∃ h : dispose r = .ok a,
    (∃ c, failure r a = some c ∧ w = .decoder (context r a) c) ∨
    failure r a = none ∧ ((∃ d, stop r a = .error d ∧ w = stopped r a d) ∨
      ∃ g, stop r a = .ok g ∧ w = finish r a (input r a h g))
theorem complete : Valid r (run r) := by
  unfold run
  split
  · rename_i d h; exact .inl ⟨d,h,rfl⟩
  · rename_i a h
    refine .inr ⟨a,h,?_⟩
    split
    · rename_i c hc; exact .inl ⟨c,hc,rfl⟩
    · rename_i hc
      refine .inr ⟨hc,?_⟩
      split
      · rename_i d hd; exact .inl ⟨d,hd,rfl⟩
      · rename_i g hg; exact .inr ⟨g,hg,rfl⟩
theorem agrees {w} (h : Valid r w) : w = run r := by
  rcases h with ⟨d,h,rfl⟩ | ⟨a,h,⟨c,hc,rfl⟩ | ⟨hc,⟨d,hd,rfl⟩ | ⟨g,hg,rfl⟩⟩⟩
  all_goals unfold run
  all_goals split <;> rename_i eq <;> rw [h] at eq <;> cases eq
  · rfl
  · rw [hc]
  · rw [hc,hd]
  · rw [hc,hg]
theorem unique {v w} (h : Valid r v) (k : Valid r w) : v = w := (agrees r h).trans (agrees r k).symm
def stage : RunRecord → ℕ
  | .savedBeliefRefusal .. | .publication .. => 0 | .decoder .. => 1 | .stop .. => 2 | .finished .. => 3
theorem exactlyOne {w} (h : Valid r w) : stage w = stage (run r) := congrArg stage (agrees r h)
def selected : RunRecord → Option Target
  | .finished _ _ _ _ rec => SelectionExpandedExplanation.chosen rec.outcome
  | _ => none
theorem live (h : dispose r = .ok a) {g} (hg : stop r a = .ok g) :
    SelectionLiveInputs.Live (input r a h g) := by
  refine ⟨?_,rfl⟩
  change (stop r a).toOption = some g
  rw [hg]; rfl
theorem sound {w t} (h : Valid r w) (ht : selected w = some t) :
    ∃ a, ∃ d : dispose r = .ok a, ∃ g, stop r a = .ok g ∧
      SelectionExpandedExplanation.chosen (SelectionExpandedExplanation.run (input r a d g)) = some t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨a,d,⟨_,_,rfl⟩ | ⟨_,⟨_,_,rfl⟩ | ⟨g,hg,rfl⟩⟩⟩
  · cases ht
  · cases ht
  · cases ht
  · exact ⟨a,d,g,hg,ht⟩
theorem located (d : dispose r = .ok a) (x : Row String)
    (hx : x ∈ SelectionMissionField.candidates (intake a)) :
    r.roster.find? (·.id == x.id) = some x := by
  unfold dispose SelectionBenefitUnrealised.dispose SelectionBenefitRequired.dispose at d
  cases e : SelectionMissionField.dispose r.pub r.roster r.stated <;> rw [e] at d <;> cases d
  unfold SelectionMissionField.dispose at e
  split at e <;> try contradiction
  rename_i h
  dsimp only at e
  split at e <;> try contradiction
  cases e
  have mem : x ∈ r.roster := by
    dsimp only at hx
    simp only [List.map_map,Function.comp_def] at hx
    simp [SelectionMissionField.candidates,intake,List.mem_filterMap] at hx
    obtain ⟨z,hz,he⟩ := hx
    have eq : z = x ∧ SelectionBenefitUnrealised.reason r.stated r.roster z = .old (.old .candidate) := by
      unfold SelectionBenefitUnrealised.entry at he
      cases he' : SelectionBenefitUnrealised.reason r.stated r.roster z <;> simp [he'] at he
      next a => cases a <;> simp_all
    exact eq.1 ▸ (SelectionMissionField.sortedPerm _).mem_iff.mp hz
  have unique := (List.perm_insertionSort (· ≤ ·) (r.roster.map Row.id)).nodup_iff.mp
    (SelectionMissionField.checked _ _ h).2.1
  cases q : r.roster.find? (·.id == x.id) with
  | none => exact (by simpa using List.find?_eq_none.mp q x mem : False).elim
  | some t =>
    have eq : t.id = x.id := by simpa using List.find?_some (p := fun v : Row String => v.id == x.id) q
    have pair := List.pairwise_map.mp unique
    have ht := List.mem_of_find?_eq_some q
    have same (rs : List (Row String)) (mem : x ∈ rs) (ht : t ∈ rs)
        (pair : rs.Pairwise (fun a b => a.id ≠ b.id)) : t = x := by
      induction rs with
      | nil => simp at mem
      | cons a xs ih =>
        rw [List.pairwise_cons] at pair
        rcases List.mem_cons.mp ht with rfl|inT <;> rcases List.mem_cons.mp mem with rfl|inX
        · rfl
        · exact (pair.1 _ inX eq).elim
        · exact (pair.1 _ inT eq.symm).elim
        · exact ih inX inT pair.2
    exact congrArg some (same _ mem ht pair)

theorem readsDecoded (d : dispose r = .ok a) (h : failure r a = none) (x : Row String)
    (hx : x ∈ SelectionMissionField.candidates (intake a)) :
    decode (own r x) x.id = .ok ((decode (own r x) x.id).toOption.getD []) ∧
    obs r x.id = if (own r x).isEmpty then
      (if r.pending x.id && !(names x.kind).isEmpty then [true] else [])
      else (decode (own r x) x.id).toOption.getD [] := by
  have e := (List.flatMap_eq_nil_iff.mp (List.head?_eq_none_iff.mp h)) x hx
  have nil := List.map_eq_nil_iff.mp e
  refine ⟨?_,?_⟩
  · unfold decode sources SelectionBenefitObservations.check
    rw [nil]
    rfl
  · rw [obs,located r a d x hx]; rfl
theorem certified {w} (h : Valid r w) (hw : stage w = 3) :
    ∃ a, ∃ d : dispose r = .ok a, ∃ g, w = finish r a (input r a d g) ∧
      SelectionExpandedExplanation.Valid (input r a d g) (SelectionExpandedExplanation.explain (input r a d g)) ∧
      ∀ x ∈ SelectionMissionField.candidates (intake a),
        decode (own r x) x.id = .ok ((decode (own r x) x.id).toOption.getD []) ∧
        (input r a d g).obs x.id = reports r x := by
  rcases h with ⟨_,_,rfl⟩ | ⟨a,d,⟨_,_,rfl⟩ | ⟨hc,⟨_,_,rfl⟩ | ⟨g,hg,rfl⟩⟩⟩
  · cases hw
  · cases hw
  · cases hw
  · exact ⟨a,d,g,rfl,SelectionExpandedExplanation.complete _ (live r a d hg),
      fun b hb => readsDecoded r a d hc b hb⟩
theorem finishValid (h : dispose r = .ok a) (hc : failure r a = none) {g} (hg : stop r a = .ok g) :
    run r = finish r a (input r a h g) ∧
    SelectionExpandedExplanation.Valid (input r a h g) (SelectionExpandedExplanation.explain (input r a h g)) :=
  ⟨(agrees r (.inr ⟨a,h,.inr ⟨hc,.inr ⟨g,hg,rfl⟩⟩⟩)).symm,
    SelectionExpandedExplanation.complete _ (live r a h hg)⟩
section
open SelectionSurvivors SelectionLumped
open CTauClassPreference (EndingClass)
open SelectionCascadeTrial (score)
open SelectionExpandedExplanation (alternative)

theorem chanceById (x : Row String) (t : Target)
    (h : SelectionMissionField.atTarget (intake a) t = some x) :
    (menu r a).feasible t = r.feasible x.id := by
  simp [menu,SelectionMissionEvidence.missionMenu,numberedChance,h]

theorem recordedChance (h : dispose r = .ok a) (g : ℝ)
    (j : I (menu r a)) (x : Row String)
    (hx : SelectionMissionField.atTarget (intake a) ((pairs (menu r a)).get j).2 = some x) :
    (alternative (input r a h g) j).chance = (r.feasible x.id).val ∧
    (alternative (input r a h g) j).G = (alternative (input r a h g) j).recompute :=
  ⟨congrArg Subtype.val (chanceById r a x _ hx),SelectionExpandedExplanation.recompute _ _⟩

theorem sameField (p : String → Chance) :
    let s := {r with feasible := p}
    dispose s = dispose r ∧ failure s a = failure r a ∧ stop s a = stop r a ∧
    (menu s a).field = (menu r a).field ∧ (menu s a).rel = (menu r a).rel ∧
    pairs (menu s a) = pairs (menu r a) ∧ work (menu s a) (code a) = work (menu r a) (code a) ∧
    ∀ i : I (menu r a), label (menu s a) i = label (menu r a) i :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem localScore (p : String → Chance) (j : I (menu r a)) (x : Row String)
    (h : SelectionMissionField.atTarget (intake a) ((pairs (menu r a)).get j).2 = some x)
    (same : p x.id = r.feasible x.id) :
    score (expand (menu {r with feasible := p} a)) j = score (expand (menu r a)) j := by
  rw [scoredBy,scoredBy]
  have eq := chanceById {r with feasible := p} a x _ h
  have q : chanceAt (menu {r with feasible := p} a) j = chanceAt (menu r a) j :=
    congrArg Subtype.val (eq.trans (same.trans (chanceById _ _ _ _ h).symm))
  rw [q]
  rfl

theorem unchangedFault (p : String → Chance) (j : I (menu r a))
    (positive : ∀ d, 0 < (r.C 0).mass () d) :
    SelectionDecision.fault (expand (menu {r with feasible := p} a)) j =
      SelectionDecision.fault (expand (menu r a)) j := by
  rw [SelectionDecision.fault,SelectionDecision.fault,scoredBy,scoredBy]
  change fault (evaluate r.C (label (menu r a) j) (chanceAt (menu {r with feasible := p} a) j)) j =
    fault (evaluate r.C (label (menu r a) j) (chanceAt (menu r a) j)) j
  cases label (menu r a) j with
  | none => rfl
  | some k =>
    rcases k with ⟨q,e,b,n⟩
    have pos (v : ℝ) : ∀ d, SelectionFeasibility.forecast v q e b d ≠ 0 → 0 < (r.C 0).mass () d :=
      fun d _ => positive d
    simp only [evaluate,termsOf,Option.map_some,assess,if_pos (pos _)]
    rfl

theorem originalScore (i : I (menu r a)) (h : ∀ id, r.feasible id = certainChance) :
    score (expand (menu r a)) i = evaluate r.C (label (menu r a) i) := by
  rw [scoredBy,chanceAt,show (menu r a).feasible = _ from certainNumbered r a h]
  rfl

theorem originalRow (i : Fin (cs a).length) (h : ∀ id, r.feasible id = certainChance) :
    SelectionCascadeTrial.row (menu r a) i =
      SelectionCascadeScores.scorePolicy ((menu r a).policies i) (menu r a).field
        (menu r a).facts (menu r a).link (menu r a).reading (menu r a).focus (menu r a).rel 1 r.C := by
  unfold SelectionCascadeTrial.row
  rw [show (menu r a).feasible = _ from certainNumbered r a h]
  rfl

/-- The expanded menu never assigns the no-pick class to an actual pick. -/
theorem pickedClass (i : I (menu r a)) :
    ∀ q e b n, label (menu r a) i = some (q,e,b,n) → e ≠ .stopTheLine := by
  let t := ((pairs (menu r a)).get i).2
  let e := pickEnding (menu r a).focus (menu r a).rel (some ⟨t,0⟩)
  have ne : e ≠ .stopTheLine := by
    unfold e pickEnding R15StrategicTarget.outcomeClass
    dsimp only
    cases (menu r a).rel (menu r a).focus t <;> simp [CTauClassPreference.scorerClass]
  intro q d b n h
  unfold label at h
  dsimp only at h
  cases hlink : (menu r a).link t with
  | none =>
    rw [show (menu r a).link ((pairs (menu r a)).get i).2 = none from hlink] at h
    have eq : e = d := congrArg Prod.fst (Prod.mk.inj (Option.some.inj h)).2
    exact eq ▸ ne
  | some l =>
    rw [show (menu r a).link ((pairs (menu r a)).get i).2 = some l from hlink] at h
    dsimp only at h
    cases u : (menu r a).reading l with
    | none => rw [u] at h; cases h
    | some v =>
      rw [u] at h
      have eq : e = d := congrArg Prod.fst (Prod.mk.inj (Option.some.inj h)).2
      exact eq ▸ ne

theorem sameChoice (h : ∀ id, r.feasible id = certainChance)
    (old : r.C = SelectionBenefitScore.pref) :
    let s := {r with C := SelectionFeasibility.preference}
    selected (run s) = selected (run r) := by
  let s := {r with C := SelectionFeasibility.preference}
  have ok : ∀ a, stop r a = .ok SelectionLiveInputs.Example.stop := by
    intro b
    rw [stop,old]
    rw [SelectionLiveInputs.stopOne,if_pos (SelectionBenefitScore.positive _)]
    rw [show (SelectionBenefitScore.pref 0).mass () .notYetEvaluated = 3/23 by norm_num [SelectionBenefitScore.pref,CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,CTauClassPreference.terminalPreference]]
    rw [← Real.log_inv]; norm_num [SelectionLiveInputs.Example.stop]
  have ok' : ∀ a, stop s a = .ok SelectionFeasibility.stop := fun b =>
    (SelectionFeasibility.stops (facts (intake b))).1
  have decision (b : Account) :
      SelectionDecision.run (expand (menu s b)) (keys (menu s b)) (Habit.uniform _) s.β
        SelectionFeasibility.stop s.draw =
      SelectionDecision.run (expand (menu r b)) (keys (menu r b)) (Habit.uniform _) r.β
        SelectionLiveInputs.Example.stop r.draw := by
    rw [← lumpedDecision,← lumpedDecision]
    change choose (classOf (menu r b)) (classScore SelectionFeasibility.preference)
      (SelectionDecision.key (expand (menu r b)) (keys (menu r b)))
      (decide ((expand (menu r b)).field = [])) _ r.draw = _
    rw [show (menu r b).C = SelectionBenefitScore.pref from old]
    apply SelectionFeasibility.shifted
    intro i
    have hp : chanceAt (menu r b) i = 1 := by
      rw [chanceAt,show (menu r b).feasible = _ from certainNumbered r b h]
      rfl
    unfold classScore classOf
    dsimp only
    rw [hp]
    cases eq : label (menu r b) i with
    | none => rfl
    | some k =>
      rcases k with ⟨q,e,can,n⟩
      exact SelectionFeasibility.shift q e can n (pickedClass r b i q e can n eq)
  change selected (run s) = selected (run r)
  cases hdisp : dispose r with
  | error e =>
    rw [← agrees s (.inl ⟨e,hdisp,rfl⟩),← agrees r (.inl ⟨e,hdisp,rfl⟩)]
    rfl
  | ok b =>
    cases hc : failure r b with
    | some c =>
      rw [← agrees s (.inr ⟨b,hdisp,.inl ⟨c,hc,rfl⟩⟩),← agrees r (.inr ⟨b,hdisp,.inl ⟨c,hc,rfl⟩⟩)]
      rfl
    | none =>
      rw [(finishValid s b hdisp hc (ok' b)).1,(finishValid r b hdisp hc (ok b)).1]
      change SelectionExpandedExplanation.chosen (liveRun (menu s b) (code b) s.β s.draw s.budget) =
        SelectionExpandedExplanation.chosen (liveRun (menu r b) (code b) r.β r.draw r.budget)
      unfold liveRun
      rw [show work (menu s b) (code b) = work (menu r b) (code b) from rfl,
        show s.budget = r.budget from rfl]
      split
      · rfl
      · change SelectionExpandedExplanation.chosen (match stop s b with
          | .error e => .error (.inl e)
          | .ok g => receipt _ _ (SelectionDecision.run (expand (menu s b)) (keys (menu s b)) _ s.β g s.draw)) =
          SelectionExpandedExplanation.chosen (match stop r b with
          | .error e => .error (.inl e)
          | .ok g => receipt _ _ (SelectionDecision.run (expand (menu r b)) (keys (menu r b)) _ r.β g r.draw))
        rw [ok',ok]
        dsimp only
        rw [decision b]
        rfl

theorem reorderedMenu (rs : List (Row String)) (h : r.roster.Perm rs) (ha : dispose r = .ok a) :
    let s := {r with roster := rs}
    menu s a = menu r a ∧ selected (run s) = selected (run r) := by
  let s := {r with roster := rs}
  have d : dispose s = .ok a := (reordered r a rs h ha ⟨0,0⟩).1
  have readings : obs s = obs r := by
    funext id
    unfold obs
    have nd : (r.roster.map Row.id).Nodup := by
      unfold dispose SelectionBenefitUnrealised.dispose SelectionBenefitRequired.dispose at ha
      cases eq : SelectionMissionField.dispose r.pub r.roster r.stated <;> rw [eq] at ha <;> cases ha
      unfold SelectionMissionField.dispose at eq
      split at eq <;> try contradiction
      rename_i check
      exact (List.perm_insertionSort (· ≤ ·) (r.roster.map Row.id)).nodup_iff.mp
        (SelectionMissionField.checked _ _ check).2.1
    have eq : rs.find? (·.id == id) = r.roster.find? (·.id == id) := by
      cases u : r.roster.find? (·.id == id) with
      | none =>
        apply List.find?_eq_none.mpr
        exact fun x hx => List.find?_eq_none.mp u x (h.mem_iff.mpr hx)
      | some x =>
        cases v : rs.find? (·.id == id) with
        | none =>
          exact (List.find?_eq_none.mp v x (h.mem_iff.mp (List.mem_of_find?_eq_some u))
            (List.find?_some (p := fun v : Row String => v.id == id) u)).elim
        | some y =>
          have same : y.id = x.id := (beq_iff_eq.mp (List.find?_some (p := fun v : Row String => v.id == id) v)).trans
            (beq_iff_eq.mp (List.find?_some (p := fun v : Row String => v.id == id) u)).symm
          exact congrArg some (List.inj_on_of_nodup_map nd (h.mem_iff.mpr (List.mem_of_find?_eq_some v))
            (List.mem_of_find?_eq_some u) same)
    rw [show s.roster = rs from rfl,eq]
    rfl
  have me : menu s a = menu r a := by unfold menu; rw [readings]; rfl
  refine ⟨me,?_⟩
  have eq : failure s a = failure r a := rfl
  have same : stop s a = stop r a := rfl
  cases hc : failure r a with
  | some c =>
    rw [← agrees s (.inr ⟨a,d,.inl ⟨c,eq.trans hc,rfl⟩⟩),← agrees r (.inr ⟨a,ha,.inl ⟨c,hc,rfl⟩⟩)]
    rfl
  | none =>
    cases hg : stop r a with
    | error e =>
      rw [← agrees s (.inr ⟨a,d,.inr ⟨eq.trans hc,.inl ⟨e,same.trans hg,rfl⟩⟩⟩),
        ← agrees r (.inr ⟨a,ha,.inr ⟨hc,.inl ⟨e,hg,rfl⟩⟩⟩)]
      rfl
    | ok g =>
      rw [(finishValid s a d (eq.trans hc) (same.trans hg)).1,(finishValid r a ha hc hg).1]
      change SelectionExpandedExplanation.chosen (liveRun (menu s a) (code a) s.β s.draw s.budget) =
        SelectionExpandedExplanation.chosen (liveRun (menu r a) (code a) r.β r.draw r.budget)
      rw [me]
end

namespace Example
open SelectionExpandedExplanation.Example (first second temp history)
abbrev value := SelectionLiveInputs.Example.stop
def raw (x : SelectionExplanation.Input String Bool lib 1) (rs : List (Record String)) : Raw :=
  ⟨x.pub,x.roster,x.stated,rs,("slice",1),7,x.store,x.promised,x.A,x.full.menu.focus,
    fun _ => .focus,x.full.menu.C,x.β,x.draw,x.budget,fun _ => false,fun _ => SelectionLumped.certainChance⟩
def one := raw first []
def two := raw (second 1) (history 1)
abbrev A := first.account
abbrev B := (second 1).account
theorem h1 : dispose one = .ok A := first.disposed
theorem h2 : dispose two = .ok B := (second 1).disposed
theorem ok1 : failure one A = none := by decide +kernel
theorem ok2 : failure two B = none := by decide +kernel
theorem stopOk (r : Raw) (a : Account) (h : r.C = SelectionBenefitScore.pref) :
    SelectionRunRecord.stop r a = .ok value := by
  unfold SelectionRunRecord.stop
  rw [h]
  have e := SelectionLiveInputs.Example.value (facts (intake a))
  cases t : SelectionLiveInputs.stopScore (facts (intake a)) 1 SelectionBenefitScore.pref <;>
    simp [SelectionLiveInputs.stopValue,t,Except.toOption] at e
  exact congrArg Except.ok e
abbrev X := input one A h1 value
abbrev Y := input two B h2 value
theorem firstRun : run one = finish one A X := (finishValid _ _ h1 ok1 (stopOk _ _ rfl)).1
theorem secondRun : run two = finish two B Y := (finishValid _ _ h2 ok2 (stopOk _ _ rfl)).1
theorem contributed : contributors two B = [("a",[]),("c",["c"])] := by decide +kernel
theorem size1 : (cs A).length = 1 := by
  have h := congrArg List.length SelectionBenefitRequired.Example.shape
  rw [List.length_map] at h
  exact h
theorem size2 : (cs B).length = 1 := by
  have h := congrArg List.length SelectionBenefitRequired.Example.shape
  rw [List.length_map] at h
  rw [cs,show facts (intake B) = SelectionBenefitRequired.Example.f from (SelectionExpandedExplanation.Example.inputs 1).1]
  exact h
theorem foreignReading :
    let z := {one with records := [⟨"0",["x"],1,.started⟩]}
    (SelectionMissionEvidence.readFor z.store (obs z) z.A z.promised "a" (.single "x")).toOption.map
      SelectionMissionReading.Read.q = some (3/5) ∧
    SelectionBenefitObservations.prior "x" ((decode z.records "x").toOption.getD []) = some (5/7) := by
  refine ⟨?_,?_⟩
  · rw [← SelectionMissionReading.priorQ]; rfl
  · have h := SelectionBenefitObservations.priorCount "x" 1
    rw [SelectionBenefitObservations.numbers.2.1] at h
    rw [show (decode [⟨"0",["x"],1,.started⟩] "x").toOption.getD [] =
      SelectionBenefitObservations.reports 1 by decide +kernel]
    exact h

theorem once :
    let z := {one with pending := (· == "a"), records := [⟨"a",["x"],1,.started⟩]}
    obs z "a" = [true] ∧ obs {z with records := ⟨"a",["x"],2,.backlog⟩ :: z.records} "a" = [] ∧
    obs {one with records := [⟨"c",["y","z"],1,.started⟩]} "c" = [true] := by decide +kernel

theorem op1 : obs one = first.obs := by
  funext b
  unfold obs
  cases (one.roster.find? (·.id == b)) <;> rfl
theorem op2 : obs two = (second 1).obs := by
  funext b
  by_cases e : b = "c"
  · subst b; decide +kernel
  · unfold obs
    cases t : two.roster.find? (·.id == b) with
    | none => simp [second,SelectionExpandedExplanation.Example.obs,e]
    | some x =>
      have eq : x.id = b := by simpa using List.find?_some (p := fun y : Row String => y.id == b) t
      simp [reports,own,two,raw,history,second,SelectionExpandedExplanation.Example.obs,e,eq,Ne.symm e]
theorem polEq (a : Account)
    (hc : (cs a).map (fun c => c.units.image (·.pattern)) = [{0}]) :
    pol a = fun _ => SelectionBenefitScore.policy := by
  funext i
  have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern)) (List.get_mem (cs a) i)
  rw [hc,List.mem_singleton] at e
  simp only [pol,SelectionPolicyConstruction.patterns,e]
  rfl
theorem eq1 : menu one A ≍ {SelectionExplanation.m first with rel := numbered one A} := by
  have hc : (cs A).map (fun c => c.units.image (·.pattern)) = [{0}] :=
    SelectionBenefitRequired.Example.shape
  unfold menu
  rw [certainNumbered _ _ (fun _ => rfl),op1,polEq _ hc]
  have e (i j : ℕ) (h : i = j) :
      SelectionMissionEvidence.missionMenu one.store first.obs one.A one.promised (intake A)
        (fun _ : Fin i => SelectionBenefitScore.policy) one.focus (numbered one A) one.C ≍
      SelectionMissionEvidence.missionMenu one.store first.obs one.A one.promised (intake A)
        (fun _ : Fin j => SelectionBenefitScore.policy) one.focus (numbered one A) one.C := by cases h; rfl
  exact e _ _ size1
theorem eq2 : menu two B ≍ {SelectionExplanation.m (second 1) with rel := numbered two B} := by
  have hc : (cs B).map (fun c => c.units.image (·.pattern)) = [{0}] := by
    unfold cs
    rw [show facts (intake B) = SelectionBenefitRequired.Example.f from (SelectionExpandedExplanation.Example.inputs 1).1]
    exact SelectionBenefitRequired.Example.shape
  unfold menu
  rw [certainNumbered _ _ (fun _ => rfl),op2,polEq _ hc]
  have e (i j : ℕ) (h : i = j) :
      SelectionMissionEvidence.missionMenu two.store (second 1).obs two.A two.promised (intake B)
        (fun _ : Fin i => SelectionBenefitScore.policy) two.focus (numbered two B) two.C ≍
      SelectionMissionEvidence.missionMenu two.store (second 1).obs two.A two.promised (intake B)
        (fun _ : Fin j => SelectionBenefitScore.policy) two.focus (numbered two B) two.C := by cases h; rfl
  exact e _ _ size2
theorem workEq (a : Account) {n : ℕ} (m : SelectionCascadeTrial.Menu n (Lookup String)) :
    SelectionSurvivors.work m (code a) = SelectionSurvivors.work m SelectionFieldReading.Example.code := by
  have t : SelectionBudget.longest (code a) = SelectionBudget.longest SelectionFieldReading.Example.code :=
    by unfold SelectionBudget.longest; congr 1; funext p; cases p <;> rfl
  unfold SelectionSurvivors.work SelectionBoundedChoice.work SelectionCandidateReading.work
  rw [t]
  rfl
theorem matchRun {n m : ℕ} (u : SelectionCascadeTrial.Menu n (Lookup String))
    (v : SelectionCascadeTrial.Menu m (Lookup String)) (e : n = m) (h : u ≍ v)
    (a : Account) (draw) : SelectionSurvivors.N u = SelectionSurvivors.N v ∧ SelectionSurvivors.liveRun u (code a) temp draw 92 ≍
      SelectionSurvivors.liveRun v SelectionFieldReading.Example.code temp draw 92 := by
  subst m; cases eq_of_heq h
  unfold SelectionSurvivors.liveRun
  rw [workEq]
  exact ⟨rfl,HEq.rfl⟩
open SelectionSurvivors SelectionCascadeTrial in
theorem sameRun (v : Menu 1 (Lookup String)) (rel : Target → Target → R20Step.TargetRelation)
    (pairsEq : pairs v = [(0,1),(0,2)]) (ok : Admitted (expand v))
    (classes : ∀ t : Target, t = 1 ∨ t = 2 → rel v.focus t = v.rel v.focus t) (draw) :
    liveRun {v with rel} SelectionFieldReading.Example.code temp draw 92 =
      liveRun v SelectionFieldReading.Example.code temp draw 92 := by
  let u := {v with rel}
  have scoreEq (i : Fin (N v)) : score (expand u) i = score (expand v) i := by
    rw [score,score,scoreAt,scoreAt]
    have mem : (pairs v).get i ∈ [(0,1),(0,2)] := by
      rw [← pairsEq]
      exact List.get_mem _ i
    have same := classes ((pairs v).get i).2 (by
      rcases List.mem_cons.mp mem with e|e
      · exact Or.inl (congrArg Prod.snd e)
      · exact Or.inr (congrArg Prod.snd (List.mem_singleton.mp e)))
    let t := ((pairs v).get i).2
    let p := targetPolicy v ((pairs v).get i).1 t
    change (SelectionCascadeScores.scorePolicy p [⟨t,0⟩] v.facts v.link v.reading v.focus rel 1 v.C v.feasible).2 =
      (SelectionCascadeScores.scorePolicy p [⟨t,0⟩] v.facts v.link v.reading v.focus v.rel 1 v.C v.feasible).2
    unfold SelectionCascadeScores.scorePolicy
    dsimp only
    rw [show R20Step.cascadePick p.steps (fun z => (v.facts z).giraffe) [⟨t,0⟩] = some ⟨t,0⟩ by
      simp [p,targetPolicy,R20Step.cascadePick,R20Step.applySelectionCascade,R20Step.applySelectionStep]]
    simp only [pickEnding,R15StrategicTarget.outcomeClass,show rel v.focus t = v.rel v.focus t from same]
  have good : Admitted (expand u) := fun i => (scoreEq i).symm ▸ ok i
  have nz : N v ≠ 0 := by simp [N,pairsEq]
  letI : NeZero (N v) := ⟨nz⟩
  let g := fun i => (ok i).choose
  have old (i) : score (expand v) i = some (.ok (g i)) := (ok i).choose_spec
  have new (i) : score (expand u) i = some (.ok (g i)) := (scoreEq i).trans (old i)
  have runEq (stop : ℝ) :
      SelectionDecision.run (expand u) (keys u) (Habit.uniform _) temp stop draw =
      SelectionDecision.run (expand v) (keys v) (Habit.uniform _) temp stop draw := by
    rw [SelectionDecision.run,SelectionDecision.run,dif_neg (show (pairs u).length ≠ 0 from nz),
      dif_neg nz,dif_pos good,dif_pos ok]
    have e := SelectionDecision.orderFree (expand v) (keys v) ok (Habit.uniform _) temp stop
      (keys u) good (Habit.uniform _) (Equiv.refl _) rfl (fun _ => rfl)
      (fun i => by
        change (pick (expand v) i).isSome ∧ (∃ g, score (expand u) i = some (.ok g) ∧ g < stop) ↔ _
        rw [scoreEq]; rfl)
      (fun i => by rw [Equiv.refl_apply, taskMass _ _ _ _ g new, taskMass _ _ _ _ g old]) draw
    refine e.trans ?_
    cases SelectionDecision.decide (expand v) (keys v) ok (Habit.uniform _) temp stop draw with
    | error _ => rfl
    | ok x => cases x <;> simp [Except.map,SelectionDecision.relabel]
  change liveRun u _ _ _ _ = _
  unfold liveRun
  simp only [show work u SelectionFieldReading.Example.code = work v SelectionFieldReading.Example.code from rfl,
    show u.facts = v.facts from rfl,show u.C = v.C from rfl,runEq]
  rfl

theorem chosenA : selected (run one) = some 1 ∧
    (SelectionExpandedExplanation.explain X).outcome ≍ (SelectionExpandedExplanation.explain first).outcome := by
  rw [firstRun]
  have h := matchRun _ _ size1 eq1 A (some ⟨0⟩)
  have ok : SelectionCascadeTrial.Admitted (SelectionSurvivors.expand (SelectionExplanation.m first)) := by
    intro i
    rw [SelectionCascadeTrial.score,SelectionSurvivors.scoreAt]
    have mem : (SelectionSurvivors.pairs (SelectionExplanation.m first)).get i ∈ [(0,1),(0,2)] := by
      rw [← show SelectionSurvivors.pairs (SelectionExplanation.m first) = [(0,1),(0,2)] from SelectionSurvivors.Example.two]
      exact List.get_mem _ i
    rcases List.mem_cons.mp mem with e|e
    · rw [e]; exact ⟨_,SelectionSurvivors.Example.scores 0⟩
    · rw [List.mem_singleton.mp e]; exact ⟨_,SelectionSurvivors.Example.scores 1⟩
  rw [sameRun (SelectionExplanation.m first) (numbered one A) SelectionSurvivors.Example.two ok (by rintro t (rfl|rfl) <;> rfl)] at h
  refine ⟨?_,h.2⟩
  have e := SelectionExpandedExplanation.Example.accepted.2.1
  change SelectionExpandedExplanation.chosen (SelectionExpandedExplanation.run X) = _
  rw [← e]
  exact SelectionExpandedExplanation.Example.target _ _ h.1 h.2
theorem chosenC : selected (run two) = some 2 ∧ stage (run two) = 3 ∧ two.unread = 7 := by
  rw [secondRun]
  have h := matchRun _ _ size2 eq2 B none
  have pairsEq : SelectionSurvivors.pairs (SelectionExplanation.m (second 1)) = [(0,1),(0,2)] :=
    SelectionSurvivors.Example.two
  have ok : SelectionCascadeTrial.Admitted (SelectionSurvivors.expand (SelectionExplanation.m (second 1))) := by
    intro i
    rw [SelectionCascadeTrial.score,SelectionSurvivors.scoreAt]
    have mem : (SelectionSurvivors.pairs (SelectionExplanation.m (second 1))).get i ∈ [(0,1),(0,2)] := by
      rw [← pairsEq]
      exact List.get_mem _ i
    rcases List.mem_cons.mp mem with e|e
    · rw [e]; exact ⟨_,SelectionExpandedExplanation.Example.pairScores 1 0⟩
    · rw [List.mem_singleton.mp e]; exact ⟨_,SelectionExpandedExplanation.Example.pairScores 1 1⟩
  rw [sameRun (SelectionExplanation.m (second 1)) (numbered two B) pairsEq ok (by rintro t (rfl|rfl) <;> rfl)] at h
  refine ⟨?_,rfl,rfl⟩
  change SelectionExpandedExplanation.chosen (SelectionExpandedExplanation.run Y) = _
  rw [← SelectionExpandedExplanation.Example.single.2]
  exact SelectionExpandedExplanation.Example.target _ _ h.1 h.2
def dup := {one with pub := {one.pub with candidates := "a" :: one.pub.candidates}}
theorem duplicate : run dup = .publication (evidence dup) (.duplicate "a") :=
  (agrees dup (.inl ⟨_,by
    simp only [dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,SelectionMissionField.dispose,
      SelectionMissionField.ids,dup,one,raw,first,SelectionLiveInputs.Example.one,SelectionExplanation.Example.first,
      SelectionMissionField.Example.pub,List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
    rfl,rfl⟩)).symm
def clash (b : String) : Raw := {one with records := [⟨"a",[b],1,.started⟩,⟨"a",[b],1,.backlog⟩]}
theorem conflict : run (clash "x") = .decoder (context (clash "x") A) ("x","a",1,[.started,.backlog]) :=
  (agrees (clash "x") (.inr ⟨A,h1,.inl ⟨("x","a",1,[.started,.backlog]),by decide +kernel,rfl⟩⟩)).symm
def setClash (b : String) : Raw :=
  {one with records := [⟨"c",["z"],1,.started⟩,⟨"c",[b],1,.backlog⟩]}
theorem secondBenefit :
    run (setClash "z") = .decoder (context (setClash "z") A) ("z","c",1,[.started,.backlog]) :=
  (agrees (setClash "z") (.inr ⟨A,h1,.inl ⟨("z","c",1,[.started,.backlog]),by decide +kernel,rfl⟩⟩)).symm
theorem splitBenefits :
    run (setClash "y") = .decoder (context (setClash "y") A) ("y","c",1,[.started,.backlog]) :=
  (agrees (setClash "y") (.inr ⟨A,h1,.inl ⟨("y","c",1,[.started,.backlog]),by decide +kernel,rfl⟩⟩)).symm
def threeRecords : Raw :=
  {one with records := [⟨"c",["y"],1,.started⟩,⟨"c",["z"],1,.started⟩,⟨"c",["z"],1,.backlog⟩]}
theorem conflictingBenefit :
    run threeRecords = .decoder (context threeRecords A) ("z","c",1,[.started,.backlog]) :=
  (agrees threeRecords (.inr ⟨A,h1,.inl ⟨_,by decide +kernel,rfl⟩⟩)).symm
theorem alteredTime : ¬ Valid (clash "x") (.decoder (context (clash "x") A) ("x","a",2,[.started,.backlog])) := by
  intro h
  have e := agrees _ h
  rw [conflict] at e
  cases e
theorem alteredSources : ¬ Valid two (.finished two.slice (ignored two B) [] two.unread
    (SelectionExpandedExplanation.explain Y)) := by
  intro h
  have e := agrees _ h
  rw [secondRun,finish,contributed] at e
  cases e
def badStop := {one with C := fun _ => CascadeEFE.point .focused}
theorem stopFailure : run badStop = stopped badStop A .inadmissibleRisk :=
  (agrees badStop (.inr ⟨A,h1,.inr ⟨ok1,.inl ⟨_,SelectionLiveInputs.Example.noStop _,rfl⟩⟩⟩)).symm
theorem unrelated : ignored (clash "z") A = [("z","a",1,[.started,.backlog])] ∧
    selected (run (clash "z")) = some 1 := by
  refine ⟨by decide +kernel,?_⟩
  have h : obs (clash "z") = obs one := by
    funext b
    unfold obs
    change ((one.roster.find? _).map _).getD [] = _
    cases t : one.roster.find? (·.id == b) with
    | none => rfl
    | some x =>
      have mem := List.mem_of_find?_eq_some t
      change x ∈ SelectionMissionField.Example.rs at mem
      simp [SelectionMissionField.Example.rs] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [(finishValid (clash "z") A h1 (by decide +kernel) (stopOk _ _ rfl)).1,← chosenA.1,firstRun]
  change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu (clash "z") A) _ _ _ _) =
    SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu one A) _ _ _ _)
  unfold menu
  rw [h]; rfl
end Example

namespace FeasibilityExample
open SelectionSurvivors SelectionLumped
open SelectionFeasibility (preference)
open SelectionMissionField.Example (pin)
open SelectionCascadeTrial (score)
open SelectionExpandedExplanation (chosen)
open CTauClassPreference (EndingClass)
open R1ThreeAxesWitness (uniform)
open SelectionGOverCascades.SelectionToken

def fresh : Chance := ⟨2/3,by norm_num,by norm_num⟩
def failed : Chance := ⟨2/11,by norm_num,by norm_num⟩
def row (id : String) (ready : Bool) :=
  SelectionMissionField.Example.row id (if ready then some 1 else none) (.single "x")
def single (b : Bool) (p : Chance) : Raw :=
  { Example.one with pub := {Example.one.pub with candidates := ["a"], sources := [("a",pin)]},
                     roster := [row "a" b], rel := fun _ => .other 0, C := preference,
                     feasible := fun _ => p, draw := none }
def both : Raw :=
  { single true fresh with pub := {Example.one.pub with candidates := ["a","b"],sources := [("a",pin),("b",pin)]},
                           roster := [row "a" true,row "b" true],
                           feasible := fun id => if id = "a" then fresh else failed }

def accounts (xs : List (Row String)) : Account :=
  xs.map fun x => ⟨x,.old (.old .candidate),["x"]⟩
def lone (b : Bool) := accounts [row "a" b]
def pair := accounts [row "a" true,row "b" true]

theorem singleOk (b : Bool) (p : Chance) : dispose (single b p) = .ok (lone b) := by
  cases b <;> rfl
theorem pairOk : dispose both = .ok pair := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    both, single, row, SelectionMissionField.Example.row,SelectionMissionField.Row.id,
    List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,
    String.le_iff_toList_le]
  rfl

theorem singleShape (b : Bool) :
    (cs (lone b)).map (fun c => c.units.image (·.pattern)) = [if b then {0} else {3}] := by
  cases b <;> decide +kernel

theorem pairShape : (cs pair).map (fun c => c.units.image (·.pattern)) = [{0}] := by
  decide +kernel

def atPair (r : Raw) (a : Account) (j : I (menu r a)) :=
  ((pairs (menu r a)).get j).2

theorem singlePair (b : Bool) (p : Chance) :
    (pairs (menu (single b p) (lone b))).map (fun u => (u.1.val,u.2)) = [(0,1)] := by
  let m := menu (single b p) (lone b)
  have size : (cs (lone b)).length = 1 := by simpa using congrArg List.length (singleShape b)
  let i : Fin (cs (lone b)).length := ⟨0,by omega⟩
  have h : bestTied m i = [1] := by
    have pol : m.policies i = if b then SelectionBenefitScore.policy else
        ⟨[.findOutBeforeBuilding],findOut (fun t => (facts (intake (lone b)) t).giraffe)
          (rankKey (intake (lone b)))⟩ := by
      have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern)) (List.get_mem (cs (lone b)) i)
      rw [singleShape,List.mem_singleton] at e
      unfold m menu SelectionMissionEvidence.missionMenu pol
      dsimp only
      rw [SelectionPolicyConstruction.patterns,e]
      cases b <;> rfl
    have e : survivors m i = [⟨1,1⟩] := by
      unfold survivors
      rw [pol]
      cases b <;> rfl
    have k : lastKey m i ⟨1,1⟩ ⟨1,1⟩ := by
      unfold lastKey
      rw [pol]
      cases b <;> simp [SelectionBenefitScore.policy,findOut,next,SelectionRankEvidence.rankStep]
    simp [bestTied,e,k,Finset.sort_singleton]
  unfold pairs
  rw [show List.finRange (cs (lone b)).length = [i] by
    apply List.ext_getElem <;> simp [size]; intros; apply Fin.ext; simp [i]; omega]
  simp [show bestTied (menu (single b p) (lone b)) i = [1] from h,i]
theorem bothPairs : (pairs (menu both pair)).map (fun u => (u.1.val,u.2)) = [(0,1),(0,2)] := by
  let m := menu both pair
  have size : (cs pair).length = 1 := by simpa using congrArg List.length pairShape
  let i : Fin (cs pair).length := ⟨0,by omega⟩
  have pol : m.policies i = SelectionBenefitScore.policy := congrFun (Example.polEq pair pairShape) i
  have e : survivors m i = [⟨1,1⟩,⟨2,1⟩] := by unfold survivors; rw [pol]; rfl
  have k : lastKey m i = fun _ _ => True := by unfold lastKey; rw [pol]; rfl
  have h : bestTied m i = [1,2] := by simp [bestTied,e,k,Finset.sort_insert,Finset.sort_singleton]
  unfold pairs
  rw [show List.finRange (cs pair).length = [i] by
    apply List.ext_getElem <;> simp [size]; intros; apply Fin.ext; simp [i]; omega]
  simp [show bestTied (menu both pair) i = [1,2] from h,i]

theorem singleScores (b : Bool) (p : Chance) (j : I (menu (single b p) (lone b))) :
    score (expand (menu (single b p) (lone b))) j =
      SelectionFeasibility.score preference p.val (3/5) .notYetEvaluated b 1 := by
  let m := menu (single b p) (lone b)
  have he := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) j)
  rw [singlePair,List.mem_singleton] at he
  have t := (Prod.mk.inj he).2
  rw [scoredBy,label,chanceAt]
  dsimp only
  rw [t]
  have pat : (m.policies ((pairs m).get j).1).patterns =
      [if b then .onlyWhatCanStartNow else .findOutBeforeBuilding] := by
    have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern))
      (List.get_mem (cs (lone b)) ((pairs m).get j).1)
    rw [singleShape,List.mem_singleton] at e
    change SelectionPolicyConstruction.patterns (base (code (lone b))) _ = _
    rw [SelectionPolicyConstruction.patterns,e]
    cases b <;> rfl
  change evaluate preference ((m.reading ("a",.inl "x")).bind (fun v =>
    shape (m.policies ((pairs m).get j).1) (initialTokens (m.facts 1)) .notYetEvaluated (SelectionR1.belowMass v))) p.val = _
  rw [show m.reading ("a",.inl "x") = some uniform from by cases b <;> rfl,
    Option.bind_some,SelectionMissionReading.priorQ]
  have e : shape (m.policies ((pairs m).get j).1) (initialTokens (m.facts 1)) .notYetEvaluated (3/5) =
      some (3/5,.notYetEvaluated,b,1) := by
    unfold shape firing SelectionBenefitScore.pat
    rw [pat]
    have t : initialTokens (m.facts 1) = if b then {ready} else {undetermined} := by cases b <;> rfl
    rw [t]
    cases b <;> simp [interpret,mkPattern,CascadeTransition.guard]
  rw [e]
  cases b <;> rfl

theorem pairScores (j : I (menu both pair)) :
    score (expand (menu both pair)) j = SelectionFeasibility.one
      (if atPair both pair j = 1 then fresh.val else failed.val) := by
  let m := menu both pair
  have he := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) j)
  rw [bothPairs,List.mem_cons,List.mem_singleton] at he
  have pol := congrFun (Example.polEq pair pairShape) ((pairs m).get j).1
  rw [scoredBy,label,chanceAt,atPair]
  dsimp only
  rw [show m.policies ((pairs m).get j).1 = SelectionBenefitScore.policy from pol]
  have shape' : shape SelectionBenefitScore.policy {ready} .notYetEvaluated (SelectionR1.belowMass uniform) =
      some (SelectionR1.belowMass uniform,.notYetEvaluated,true,1) := by
    have e : firing SelectionBenefitScore.policy {ready} = {0} := by ext i; fin_cases i; decide
    simp [shape,e,SelectionBenefitScore.pat,SelectionBenefitScore.policy,interpret,mkPattern]
  rcases he with h|h <;> rw [(Prod.mk.inj h).2] <;>
    change evaluate preference (shape SelectionBenefitScore.policy {ready} .notYetEvaluated
      (SelectionR1.belowMass uniform)) _ = _ <;> rw [shape'] <;> rfl

/-- The selected target is read through the publication, decoder, stop
and budget checks. No alternative is removed for having a low chance. -/
theorem outcomeAt {z : ℝ} (r : Raw) (a : Account) (h : dispose r = .ok a) (hc : failure r a = none)
    (stopEq : stop r a = .ok z) (budget : work (menu r a) (code a) ≤ r.budget)
    (nonempty : (expand (menu r a)).field ≠ []) (nz : N (menu r a) ≠ 0)
    (g : I (menu r a) → ℝ)
    (ok : ∀ i, score (expand (menu r a)) i = some (.ok (g i))) :
    ((∀ i, z ≤ g i) ∧ selected (run r) = none) ∨
    (∃ i, g i < z ∧
      (∀ j, g j < z → g i ≤ g j) ∧
      (∀ j, g j = g i → j = i) ∧ selected (run r) = some (atPair r a i)) ∨
    (∃ i j, i ≠ j ∧ g i = g j) := by
  let m := menu r a
  let y := expand m
  have result : selected (run r) = chosen (liveRun m (code a) r.β r.draw r.budget) := by
    rw [(finishValid _ _ h hc stopEq).1]
    rfl
  rw [result]
  have live := sameWithin m (code a) r.β r.draw r.budget budget stopEq
  letI : NeZero (N m) := ⟨nz⟩
  have all : SelectionCascadeTrial.Admitted y := fun i => ⟨_,ok i⟩
  have eligible (i : I m) : SelectionDecision.eligible y z i ↔
      g i < z := by
    unfold SelectionDecision.eligible
    rw [show score y i = _ from ok i]
    simp [y,forced]
  have mass (i j : I m) :
      SelectionCascadeTrial.mass y all (Habit.uniform _) r.β j ≤
      SelectionCascadeTrial.mass y all (Habit.uniform _) r.β i ↔ g i ≤ g j := by
    have eq (k : I m) : SelectionLumped.g m (classOf m k) = g k :=
      Except.ok.inj (Option.some.inj ((valid m all k).symm.trans (ok k)))
    rw [prefers,eq,eq]
  rw [live,SelectionDecision.run,dif_neg nz,dif_pos all,SelectionDecision.decide,if_neg nonempty]
  by_cases none : ∃ i, SelectionDecision.eligible y z i
  · rw [if_neg (not_not.mpr none)]
    obtain ⟨i,hi,least⟩ := Finset.exists_min_image (Finset.univ.filter (SelectionDecision.eligible y z))
      g (by obtain ⟨k,hk⟩ := none; exact ⟨k,by simp [hk]⟩)
    have win := (Finset.mem_filter.mp hi).2
    have least' (j) (hj : g j < z) := least j (by simp [(eligible j).mpr hj])
    by_cases tied : ∃ i j, i ≠ j ∧ g i = g j
    · exact .inr (.inr tied)
    have unique (j) (eq : g j = g i) : j = i := by
      by_contra ne
      exact tied ⟨j,i,ne,eq⟩
    have best : Finset.univ.filter (SelectionDecision.best y all (Habit.uniform _) r.β z) = {i} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,SelectionDecision.best,eligible,mass]
      exact ⟨fun h => unique k (le_antisymm (h.2 _ ((eligible i).mp win)) (least' _ h.1)),
        fun h => h ▸ ⟨(eligible i).mp win,least'⟩⟩
    rw [SelectionDecision.tied,best,Finset.image_singleton,SelectionDecision.drawAt,if_pos (Finset.card_singleton _)]
    simp only [Finset.sort_singleton]
    refine .inr (.inl ⟨i,(eligible i).mp win,least',unique,?_⟩)
    change SelectionCascadeTrial.pick y i = _
    rw [forced]
    rfl
  · rw [if_pos none]
    exact .inl ⟨fun i => le_of_not_gt fun lt => none ⟨i,(eligible i).mpr lt⟩,rfl⟩

theorem outcome (r : Raw) (a : Account) (h : dispose r = .ok a) (hc : failure r a = none)
    (pref : r.C = preference) (budget : work (menu r a) (code a) ≤ r.budget)
    (nonempty : (expand (menu r a)).field ≠ []) (nz : N (menu r a) ≠ 0)
    (g : I (menu r a) → ℝ)
    (ok : ∀ i, score (expand (menu r a)) i = some (.ok (g i))) :
    ((∀ i, SelectionFeasibility.stop ≤ g i) ∧ selected (run r) = none) ∨
    (∃ i, g i < SelectionFeasibility.stop ∧
      (∀ j, g j < SelectionFeasibility.stop → g i ≤ g j) ∧
      (∀ j, g j = g i → j = i) ∧ selected (run r) = some (atPair r a i)) ∨
    (∃ i j, i ≠ j ∧ g i = g j) := by
  exact outcomeAt r a h hc (by rw [stop,pref]; exact (SelectionFeasibility.stops _).1)
    budget nonempty nz g ok

theorem oneChoice (b : Bool) (p : Chance) (g : ℝ)
    (hg : SelectionFeasibility.score preference p.val (3/5) .notYetEvaluated b 1 = some (.ok g)) :
    selected (run (single b p)) = if g < SelectionFeasibility.stop then some 1 else none := by
  let m := menu (single b p) (lone b)
  have length : N m = 1 := by simpa [N,m] using congrArg List.length (singlePair b p)
  have h := outcome (single b p) (lone b) (singleOk b p) (by cases b <;> simp [failure,relevant,own,single,Example.one,Example.raw,SelectionBenefitObservations.table,SelectionBenefitObservations.bad])
    rfl (by
      rw [SelectionSurvivors.work,show (pairs (menu (single b p) (lone b))).length = 1 from length]
      change SelectionBoundedChoice.work (code (lone b)) (facts (intake (lone b))) (field (intake (lone b))) +
        1 * (SelectionBudget.longest (code (lone b)) * lib.card * (field (intake (lone b))).length + lib.card) ≤ 92
      cases b <;> decide +kernel) (by cases b <;> exact List.cons_ne_nil _ _)
    (by omega : N m ≠ 0) (fun _ => g) (fun j => (singleScores b p j).trans hg)
  let i : I m := ⟨0,by omega⟩
  have one (j : I m) : atPair (single b p) (lone b) j = 1 := by
    have mem := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) j)
    rw [singlePair,List.mem_singleton] at mem
    exact (Prod.mk.inj mem).2
  rcases h with ⟨hi,eq⟩ | ⟨j,lt,_,_,eq⟩ | ⟨j,k,ne,_⟩
  · rw [eq,if_neg (hi i).not_gt]
  · rw [eq,one j,if_pos lt]
  · exact (ne (Fin.ext (by have a := j.isLt; have b := k.isLt; change _ < N m at a b; omega))).elim

theorem singleRuns :
    selected (run (single true fresh)) = some 1 ∧ selected (run (single true failed)) = none ∧
    selected (run (single false fresh)) = some 1 ∧ selected (run (single false failed)) = none := by
  obtain ⟨g,h,l⟩ := SelectionFeasibility.freshWins
  obtain ⟨z,k,w⟩ := SelectionFeasibility.failedLoses
  rw [SelectionFeasibility.one,SelectionMissionReading.priorQ,SelectionFeasibility.initial] at h
  rw [SelectionFeasibility.one,SelectionMissionReading.priorQ,SelectionFeasibility.mismatch] at k
  obtain ⟨a,b,ha,hb,lo,hi⟩ := SelectionFeasibility.blockedComparison (3/5) .notYetEvaluated 1 le_rfl (by decide)
  rw [SelectionFeasibility.initial] at ha
  rw [SelectionFeasibility.mismatch] at hb
  rw [oneChoice _ _ _ h,oneChoice _ _ _ k,oneChoice _ _ _ ha,oneChoice _ _ _ hb,
    if_pos l,if_neg w.not_gt,if_pos lo,if_neg hi.not_gt]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem bothRun : selected (run both) = some 1 := by
  let m := menu both pair
  have length : N m = 2 := by simpa [N,m] using congrArg List.length bothPairs
  let i : I m := ⟨0,by omega⟩
  have atZero : atPair both pair i = 1 := by
    have e := congrArg (fun l => l[0]?) bothPairs
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
    exact (Prod.mk.inj (Option.some.inj e)).2
  obtain ⟨g,h,l⟩ := SelectionFeasibility.freshWins
  obtain ⟨z,k,w⟩ := SelectionFeasibility.failedLoses
  rw [SelectionFeasibility.initial] at h
  rw [SelectionFeasibility.mismatch] at k
  let G := fun j => if atPair both pair j = 1 then g else z
  have ok (j) : score (expand m) j = some (.ok (G j)) := by
    rw [pairScores]
    unfold G
    split
    · exact h
    · exact k
  have res := outcome both pair pairOk (by decide +kernel) rfl (by
    rw [SelectionSurvivors.work,show (pairs (menu both pair)).length = 2 from length]
    decide +kernel)
    (List.cons_ne_nil _ _) (by omega : N m ≠ 0) G ok
  have atOne (j : I m) : atPair both pair j = j.val + 1 := by
    have e := congrArg (fun l => l[j.val]?) bothPairs
    rw [List.getElem?_map,List.getElem?_eq_getElem j.isLt] at e
    have bound : j.val < 2 := by omega
    have e' := (Prod.mk.inj (Option.some.inj (e.trans (List.getElem?_eq_getElem bound)))).2
    change atPair both pair j = _ at e'
    rw [e']
    have eq (t : Fin 2) : ([(0,1),(0,2)].get t).2 = t.val+1 := by fin_cases t <;> rfl
    exact eq ⟨j.val,bound⟩
  rcases res with ⟨bad,_⟩ | ⟨j,lt,_,_,eq⟩ | ⟨j,k,ne,eq⟩
  · exact (l.not_ge (by simpa [G,atZero] using bad i)).elim
  · unfold G at lt
    split at lt
    · rw [eq,‹atPair both pair j = 1›]
    · exact (w.not_gt lt).elim
  · unfold G at eq
    rw [atOne,atOne] at eq
    have bound : j.val < 2 := j.isLt.trans_eq length
    have bound' : k.val < 2 := k.isLt.trans_eq length
    have diff : j.val ≠ k.val := fun e => ne (Fin.ext e)
    have e : (if j.val = 0 then g else z) = (if k.val = 0 then g else z) := by
      simpa only [show ∀ x : ℕ, x + 1 = 1 ↔ x = 0 by intro x; omega] using eq
    rcases show j.val = 0 ∨ j.val = 1 by omega with x|x <;>
      rcases show k.val = 0 ∨ k.val = 1 by omega with y|y
    · exact (diff (x.trans y.symm)).elim
    · simp [x,y] at e
      linarith
    · simp [x,y] at e
      linarith
    · exact (diff (x.trans y.symm)).elim

end FeasibilityExample
end
end DarkTower.WarMachine.SelectionRunRecord
