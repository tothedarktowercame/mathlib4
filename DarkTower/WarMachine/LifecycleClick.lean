import DarkTower.WarMachine.LifecycleFirstFit
import DarkTower.WarMachine.SituatedTypingChoice

/-!
One click on a chosen mission. Each eligible work action gets the direct
lifecycle trial's forecast at its own prior. Handover here is a fill attempt.
Typing uses LifecycleFirstFit.write for a cited, eligible index on the
chosen hole. The click sees the text and catalogue before it chooses. A rejected
receipt is retained without changing the mission. Completion concerns rows,
with no change to the roster flag or inference about benefit realisation.
The interim trial scores writing a pattern like typing another row at the
prior, so those actions tie. No cap bounds repeated writes. A successful
supply returns proposed additions separately for the next library reading.
-/
namespace DarkTower.WarMachine.LifecycleClick
open DarkTower.AIF PolicyRollout PolicyHorizon
open LifecycleStart LifecycleHole LifecycleHoleRows LifecycleHoleWork LifecycleTurn
open LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (Defaults base obs typeG stopG)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue Index EligibleIndex)
open LifecyclePatternInput (FittedPattern)
noncomputable section
open scoped Classical

inductive Action where
  | typeHole (i : String)
  | writePattern (i : String)
  | attemptFill (i : String)
  | stop
  | done
  deriving DecidableEq

structure ViewOn (V : Type) [Fintype V] [DecidableEq V] where
  text : String
  cat : Catalogue V

abbrev View := ViewOn Unit
abbrev MoveFor (V : Type) [Fintype V] [DecidableEq V] :=
  StructuralMove Unit Unit Unit Unit (FittedPattern V × CascadeBuild.Verdict)

inductive VerdictOn (V : Type) [Fintype V] [DecidableEq V] where
  | typing (name : String)
      (readThen : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict)
  | supply (moves : List (MoveFor V))
  | fill (statement : HoleStatement) (o : HoleObservation)
  | nothing

/-- Only the rendered answer survives a rejection. An unknown name has no
cited pattern from which a statement or hash could be recovered. -/
structure Citation where
  row : String
  name : String
  hash : String
  textHash : String

def citation {V : Type} [Fintype V] [DecidableEq V] (p : FittedPattern V) : Citation :=
  ⟨p.rowId,p.patternId,p.patternHash,p.reading.contentHash⟩

inductive Rejection where
  | wrongAction | unknownPattern | ineligible | noUsablePattern | wrongRow | invalidFill

inductive Answer where
  | typing (cited : Citation) (statement fitter judge receipt : String) (d : TypingVerdict)
  | unknown (name receipt : String) (d : TypingVerdict)
  | supply (cited : List Citation)
  | fill (statement : String) (o : HoleObservation)
  | nothing

inductive EntryOn (V : Type) [Fintype V] [DecidableEq V] where
  | typing (b : TypingBreadcrumb)
  | fill (statement : HoleStatement) (o : HoleObservation) (prior posterior : ℚ)
  | rejected (a : Action) (reason : Rejection) (answer : Answer)

structure SavedOn (V : Type) [Fintype V] [DecidableEq V] where
  mission : LifecyclePlanBoundary.Mission V (SelectionMissionReading.Key String)
  trail : List (EntryOn V)

abbrev Verdict := VerdictOn Unit
abbrev Entry := EntryOn Unit
abbrev Saved := SavedOn Unit

variable {V : Type} [Fintype V] [DecidableEq V]

def judgments (trail : List (EntryOn V)) : List TypingBreadcrumb :=
  trail.filterMap fun
    | .typing b => some b
    | _ => none

def typingBelief (s : SavedOn V) (i : String) : ℚ :=
  (s.trail.reverse.findSome? fun
    | .typing b => if b.before.id = i then some b.posteriorAdequate else none
    | _ => none).getD provisional.adequacy

/-- The caller supplies the particular realisation of this mission's benefit. -/
def fresh (x : StartInput) (fact : V) : SavedOn V :=
  ⟨⟨(start x).entry,(start x).rows,⟨∅,fun _ h => (Finset.notMem_empty _ h).elim⟩,
    fun id => if id = (row x).hole.id then {fact} else ∅⟩,[]⟩

theorem freshGoal (x : StartInput) (fact : V) :
    (fresh x fact).mission.wantOf (row x).hole.id = {fact} ∧
    LifecycleFirstFit.DistinctGoals (fresh x fact).mission := by
  simp [fresh,LifecycleFirstFit.DistinctGoals,start]

def resume (x : StartInput) (saved : Option Saved) : Saved :=
  saved.getD ⟨LifecycleStart.initial none x, []⟩

/-- A filled row needs no work. Otherwise its goal must be nonempty and held.
An empty goal says nothing was stated. It cannot deliver an untouched mission. -/
def settled (s : SavedOn V) (r : Row) : Prop :=
  LifecycleHoleContext.Filled r ∨
    (s.mission.wantOf r.hole.id).Nonempty ∧
    s.mission.wantOf r.hole.id ⊆ (LifecycleFirstFit.facts s.mission).holds

def delivered (s : SavedOn V) : Bool :=
  s.mission.rows.all fun r => decide (r.scope = .inScope → settled s r)

/-- Credit the facts actually held, including those owed by several rows. -/
def finish (s : SavedOn V) := (LifecycleFirstFit.facts s.mission).holds

theorem sources (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows) (done : settled s r)
    {v : V} (wanted : v ∈ s.mission.wantOf r.hole.id) :
    v ∈ s.mission.stated.holds ∨ ∃ t ∈ s.mission.rows, LifecycleHoleContext.Filled t ∧
      v ∈ s.mission.wantOf t.hole.id := by
  rcases done with filled | covered
  · exact .inr ⟨r,listed,filled,wanted⟩
  · exact LifecycleHoleContext.held.mp (covered.2 wanted)

theorem agrees (s : SavedOn V) (h : ∀ r ∈ s.mission.rows, r.scope = .inScope →
    (s.mission.wantOf r.hole.id).Nonempty) :
    delivered s = true ↔ LifecyclePlanBoundary.report (fun _ : Unit => s.mission) ()
      (finish s) = .delivered := by
  simp [delivered, LifecyclePlanBoundary.report, LifecyclePlanBoundary.missing, finish,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro done r hr sc v hv
    exact LifecycleHoleContext.held.mpr (sources s r hr ((done r hr).resolve_left (not_not.mpr sc)) hv)
  · intro done r hr
    by_cases sc : r.scope = .inScope
    · exact .inr (.inr ⟨h r hr sc, done r hr sc⟩)
    · exact .inl sc

theorem freshOpen (x : StartInput) (v : V) : delivered (fresh x v) = false := by
  simp [delivered,settled,fresh,start,row,LifecycleFirstFit.facts,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]

theorem filledDone (s : SavedOn V) (r : Row) (h : LifecycleHoleContext.Filled r) :
    settled s r := .inl h

/-- A saved row without a scalar gets the same prior as a fresh row. -/
def canFill (rs : List Row) (r : Row) (i : String) : Prop :=
  Available rs r ∧ r.hole.resolver ≠ .operator ∧ i = r.hole.id ∧ ∃ q, r.hole.typing = .typed q

def offer (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  if ∃ i, EligibleIndex c.text s.mission (judgments s.trail) c.cat i r then
    Action.typeHole r.hole.id else .writePattern r.hole.id

def menu (s : SavedOn V) (skip : Row → Prop) (ask : Row → Action := fun r => .typeHole r.hole.id) : Finset Action :=
  insert .stop (s.mission.rows.flatMap fun r =>
    if skip r then [] else
      (if CanWork s.mission.rows r (.typeHole r.hole.id "") then [ask r] else []) ++
      (if canFill s.mission.rows r r.hole.id then [Action.attemptFill r.hole.id] else [])).toFinset

variable (c : ViewOn V)
def actions (s : SavedOn V) := menu s (settled s) (offer c s)

theorem offers (s : SavedOn V) (r : Row) (work : CanWork s.mission.rows r (.typeHole r.hole.id ""))
    (openRow : ¬ settled s r) (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    (Action.typeHole r.hole.id ∈ actions c s ↔
      ∃ i, EligibleIndex c.text s.mission (judgments s.trail) c.cat i r) ∧
    (Action.writePattern r.hole.id ∈ actions c s ↔
      ¬ ∃ i, EligibleIndex c.text s.mission (judgments s.trail) c.cat i r) := by
  have key (t : Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :=
    List.inj_on_of_nodup_map unique ht work.1.1 eq
  have listed := work.1.1
  simp [actions,menu,offer]
  simp only [eq_ite_iff]
  grind

theorem noWork (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) (h : settled s r) :
    Action.typeHole r.hole.id ∉ actions c s ∧ Action.attemptFill r.hole.id ∉ actions c s ∧
    Action.writePattern r.hole.id ∉ actions c s := by
  have key (t : Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :=
    List.inj_on_of_nodup_map unique ht listed eq
  simp [actions,menu,offer]
  simp only [eq_ite_iff]
  grind

abbrev Work (s : SavedOn V) := ↥(actions c s)
def idle (s : SavedOn V) : Work c s := ⟨.stop, by simp [actions,menu]⟩

def prior (s : SavedOn V) : Action → ℚ
  | .attemptFill i => ((s.mission.rows.find? (fun r => r.hole.id == i)).bind Row.belief).getD provisional.adequacy
  | _ => provisional.adequacy

def direct (b : ℚ) :=
  base { provisional with
    adequacy := max 0 (min 1 b)
    lo := le_max_left _ _
    hi := max_le zero_le_one (min_le_left _ _) }

def channel : Action → SliceAction
  | .typeHole _ | .writePattern _ | .attemptFill _ => .attempt
  | _ => .returnToOperator

def forecast (s : SavedOn V) {m : Finset Action} (a : ↥m) :=
  rolloutState (direct (prior s a.val)).gen.model (fun _ => channel a.val) 1

def trialOn (s : SavedOn V) (m : Finset Action) : Trial SliceState SliceObservation ↥m 1 :=
  let t := base provisional
  let m := t.gen.model
  { gen := ⟨{ B := fun a _ => forecast s a
              B_nonneg := fun _ _ => rolloutState_nonneg _ _ _
              B_rowsum := fun _ _ => rolloutState_sum _ _ _
              A := m.A, A_nonneg := m.A_nonneg, A_colsum := m.A_colsum
              q₀ := m.q₀, q₀_nonneg := m.q₀_nonneg, q₀_sum := m.q₀_sum },
            t.gen.C, Habit.uniform _⟩
    betaPrior := t.betaPrior
    horizon_pos := t.horizon_pos }

def trial (s : SavedOn V) := trialOn s (actions c s)
def scoreOn (s : SavedOn V) (m : Finset Action) (a : ↥m) :=
  (trialOn s m).expectedFreeEnergy obs (fun _ => a) 0
def G (s : SavedOn V) (a : Work c s) := scoreOn s (actions c s) a

theorem directG (s : SavedOn V) (a : Work c s) :
    G c s a = (direct (prior s a.val)).expectedFreeEnergy obs (fun _ => channel a.val) 0 := by
  let d := provisional.cost
  have hb (b : ℚ) : (direct b).beliefUnder obs (fun _ => channel a.val) 0 =
      some (initialBeliefAsBelief (direct b).gen.model) := by
    rw [Trial.beliefUnder_zero _ _ _ attemptPolicy]
    exact step_zero_belief_eq_initial provisional.instrument d.mass d.mass d.nonneg d.sum_one d.nonneg d.sum_one (max 0 (min 1 b))
      (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) provisional.preference .low (by norm_num [d, provisional, LifecycleHoleAttemptCost.lowPoint])
  have h : (trial c s).beliefUnder obs (fun _ => a) 0 =
      some (initialBeliefAsBelief (trial c s).gen.model) :=
    step_zero_belief_eq_initial provisional.instrument d.mass d.mass d.nonneg d.sum_one d.nonneg d.sum_one _
      provisional.lo provisional.hi provisional.preference .low (by norm_num [d, provisional, LifecycleHoleAttemptCost.lowPoint])
  unfold G scoreOn Trial.expectedFreeEnergy
  unfold trial at h
  rw [h, hb]
  simp [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, Trial.noveltyFrom,
    Trial.noveltyStep, trialOn, stepRisk, stepAmbiguity, predictedOutcome, rolloutState,
    policySeq, restOfPolicy, planningModel, rowEntropy, forecast, initialBeliefAsBelief,
    show (direct (prior s a.val)).gen.model.A = (base provisional).gen.model.A from rfl,
    show (direct (prior s a.val)).gen.C = (base provisional).gen.C from rfl,
    show (direct (prior s a.val)).novelty = fun _ _ => 0 from rfl]
  have total (c : ℝ) : (∑ z, c * (base provisional).gen.model.q₀ z) = c := by
    rw [← Finset.mul_sum, (base provisional).gen.model.q₀_sum, mul_one]
  simp only [total]

/-- With common initial F, uniform habit and precision one, minimise G.
A tie admits any minimiser. -/
theorem sameScore (s : SavedOn V) (a b : Work c s) (i j : String)
    (ha : a.val = .writePattern i) (hb : b.val = .typeHole j) : G c s a = G c s b := by
  rw [directG,directG,ha,hb]
  rfl

theorem minimum (s : SavedOn V) : ∃ a : Work c s, ∀ b : Work c s, G c s a ≤ G c s b := by
  letI : Nonempty (Work c s) := ⟨idle c s⟩
  obtain ⟨a, _, h⟩ := Finset.exists_min_image Finset.univ (G c s) Finset.univ_nonempty
  exact ⟨a, fun b => h b (Finset.mem_univ _)⟩

def best (s : SavedOn V) : Work c s := (minimum c s).choose

def decision (d : Bool) (m : Finset Action) (g : ↥m → EReal)
    (existsMin : ∃ a, ∀ b, g a ≤ g b) : Action :=
  if d then Action.done else existsMin.choose.val

def choose (s : SavedOn V) : Action := decision (delivered s) (actions c s) (G c s) (minimum c s)

theorem choose_eq (s : SavedOn V) : choose c s = if delivered s then .done else (best c s).val := rfl

def ready (s : SavedOn V) :=
  ∀ r ∈ s.mission.rows, ¬ settled s r → CanWork s.mission.rows r (.typeHole r.hole.id "") →
    ∃ i, EligibleIndex c.text s.mission (judgments s.trail) c.cat i r

theorem sameActions (s : SavedOn V) (ok : ready c s) :
    actions c s = menu s (settled s) := by
  unfold actions menu
  congr 2
  apply List.flatMap_congr
  intro r hr
  by_cases done : settled s r
  · simp [done]
  by_cases work : CanWork s.mission.rows r (.typeHole r.hole.id "")
  · simp [done,work,offer,ok r hr done work]
  · simp [done,work]

theorem unchanged (s : SavedOn V) (ok : ready c s) :
    let m := menu s (settled s)
    actions c s = m ∧
    (∀ a : Work c s, ∀ b : ↥m, a.val = b.val → G c s a = scoreOn s m b) ∧
    ∀ e, choose c s = decision (delivered s) m (scoreOn s m) e := by
  have act := sameActions c s ok
  generalize menu s (settled s) = m at act ⊢
  subst m
  exact ⟨rfl,fun _ _ eq => congrArg _ (Subtype.ext eq),fun _ => rfl⟩

theorem previous (s : SavedOn V) (ok : ready c s)
    (h : ∀ r ∈ s.mission.rows, settled s r → LifecycleHoleContext.Filled r) :
    let m := menu s (fun _ => False)
    let d := s.mission.rows.all fun r => decide (r.scope = .inScope → ∃ q, r.hole.typing = .filled q)
    delivered s = d ∧ actions c s = m ∧
    (∀ a : Work c s, ∀ b : ↥m, a.val = b.val → G c s a = scoreOn s m b) ∧
    ∀ e, choose c s = decision d m (scoreOn s m) e := by
  have act : actions c s = menu s (fun _ => False) := by
    rw [sameActions c s ok]
    unfold menu
    congr 2
    apply List.flatMap_congr
    intro r hr
    by_cases done : settled s r
    · obtain ⟨_,q,hq⟩ := h r hr done
      simp [done,CanWork,canFill,hq]
    · simp [done]
  have del : delivered s = s.mission.rows.all
      (fun r => decide (r.scope = .inScope → ∃ q, r.hole.typing = .filled q)) := by
    simp only [delivered, List.all_eq, decide_eq_decide, decide_eq_true_eq]
    refine forall_congr' fun r => imp_congr_ctx Iff.rfl fun hr => ?_
    exact ⟨fun f sc => (h r hr (f sc)).2,fun f sc => .inl ⟨sc,f sc⟩⟩
  refine ⟨del,act,?_,?_⟩
  · generalize menu s (fun _ => False) = m at act ⊢
    subst m
    exact fun _ _ eq => congrArg _ (Subtype.ext eq)
  · generalize menu s (fun _ => False) = m at act ⊢
    subst m
    rw [choose, del]
    intro e
    rfl


theorem selected (s : SavedOn V) :
    (trial c s).Selects obs (trial c s).betaPrior 0 Nat.one_pos (best c s) := by
  intro u
  have mass (v : Work c s) :
      (trial c s).actionMass obs (trial c s).betaPrior 0 Nat.one_pos v =
        (trial c s).policyPosterior obs (trial c s).betaPrior 0 (fun _ => v) := by
    rw [Trial.actionMass, Finset.sum_eq_single (fun _ => v)]
    · simp
    · intro p _ h
      exact if_neg fun e => h (by funext i; fin_cases i; exact e)
    · simp
  rw [mass, mass]
  unfold Trial.policyPosterior extendedPolicyPosterior
  apply ENNReal.div_le_div_right
  unfold extendedPolicyWeight
  apply mul_le_mul_right
  apply EReal.exp_monotone
  dsimp only
  rw [Trial.freeEnergy_zero _ _ _ (fun _ => best c s)]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_le_add_left
  apply EReal.neg_le_neg_iff.mpr
  exact mul_le_mul_of_nonneg_left ((minimum c s).choose_spec u)
    (EReal.coe_nonneg.mpr (PolicyPrecision.policyPrecision_pos _).le)

theorem chooses (s : SavedOn V) (h : delivered s = false) (a : Work c s)
    (lt : ∀ b : Work c s, b ≠ a → G c s a < G c s b) : choose c s = a.val := by
  have le : G c s (best c s) ≤ G c s a :=
    (minimum c s).choose_spec a
  have eq : best c s = a := by_contra fun ne => (lt _ ne).not_ge le
  simp [choose_eq, h, eq]

def update (b : ℚ) (v : ObservationValue) : ℚ :=
  let p := provisional.instrument.reliability.probability
  let k := if v = .passingWitness then p else 1 - p
  k * b / (k * b + (1 - k) * (1 - b))

theorem marginal (b : ℚ) (v : ObservationValue) :
    (update b v : ℝ) = bayesClaim provisional.instrument v b := by
  cases v <;> simp [update, bayesClaim, instrumentLikelihood, provisional, LifecycleTurn.Examples.instrument]

def writeFill (s : SavedOn V) (r : Row) (e : EntryOn V) : SavedOn V :=
  ⟨{ s.mission with rows := s.mission.rows.map fun t => if t.hole.id = r.hole.id then r else t },
    s.trail ++ [e]⟩

def resolve (name : String) : Option (Index c.cat) :=
  c.cat.findFinIdx? fun p => p.1.patternId == name

def usable (s : SavedOn V) (id : String) (p : FittedPattern V) :=
  p.rowId = id ∧ (∃ r ∈ s.mission.rows, r.hole.id = id ∧ r.hole.place.reading = p.reading) ∧
    ¬ ∃ b ∈ judgments s.trail, b.before.id = id ∧
    b.observation.evidence.artifactRevision = p.reading.contentHash ∧
    b.observation.verdict = .inadequate ∧ ∃ n, b.observation.pattern = some (n,p.patternHash)

def additions (s : SavedOn V) (id : String) (moves : List (MoveFor V)) : Catalogue V :=
  moves.filterMap fun
    | .newPattern p => if usable s id p.1 then some p else none
    | _ => none

def proposed (s : SavedOn V) (a : Action) (v : VerdictOn V) : Catalogue V :=
  match a, v with
  | .writePattern id, .supply moves => additions s id moves
  | _, _ => []

def rendered (p : FittedPattern V) (reader : Finset V → HoleStatement) (receipt : String)
    (d : TypingVerdict) : Answer :=
  .typing (citation p) (reader p.square.thenYields) p.fitter p.judge receipt d

def supplied (moves : List (MoveFor V)) : Answer :=
  .supply (moves.filterMap fun m => match m with | .newPattern p => some (citation p.1) | _ => none)

def describe : VerdictOn V → Answer
  | .typing name reader receipt d => match resolve c name with
    | none => .unknown name receipt d
    | some i => rendered (c.cat.get i).1 reader receipt d
  | .supply moves => supplied moves
  | .fill q o => .fill q o
  | .nothing => .nothing

def apply (s : SavedOn V) (a : Action) (v : VerdictOn V) : SavedOn V :=
  let reject := fun reason answer => { s with trail := s.trail ++ [.rejected a reason answer] }
  let find := fun i => s.mission.rows.find? (fun r => r.hole.id == i)
  match a, v with
  | .typeHole id, .typing name readThen receipt d =>
    match resolve c name with
    | none => reject .unknownPattern (.unknown name receipt d)
    | some i =>
      if h : ∃ r, EligibleIndex c.text s.mission (judgments s.trail) c.cat i r ∧ r.hole.id = id then
        let result := LifecycleFirstFit.write h.choose_spec.1 readThen receipt d
        ⟨result.1, s.trail ++ result.2.map EntryOn.typing⟩
      else reject .ineligible (rendered (c.cat.get i).1 readThen receipt d)
  | .writePattern id, .supply moves =>
    if additions s id moves = [] then reject .noUsablePattern (supplied moves) else s
  | .attemptFill i, .fill q o =>
    match find i with
    | none => reject .wrongRow (.fill q o)
    | some r =>
      if canFill s.mission.rows r i ∧ r.hole.typing = .typed q ∧
          o.holeId = i ∧ JudgeIndependent o ∧ o.instrument = provisional.instrument then
        let b := r.belief.getD provisional.adequacy
        let next := update b o.value
        let hole := if o.value = .passingWitness then { r.hole with typing := .filled q } else r.hole
        writeFill s { r with hole, belief := some next } (.fill q o b next)
      else reject (if o.holeId = i then .invalidFill else .wrongRow) (.fill q o)
  | .done, _ | .stop, .nothing => s
  | _, _ => reject .wrongAction (describe c v)

theorem unknown (s : SavedOn V) (id name : String) (none : resolve c name = none)
    (reader : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let v := VerdictOn.typing name reader receipt d
    apply c s (.typeHole id) v = {s with trail := s.trail ++
      [.rejected (.typeHole id) .unknownPattern (.unknown name receipt d)]} := by
  simp [apply,none]

section Typing
variable {s : SavedOn V} {i : Index c.cat} {r : Row}
  (reader : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict)

theorem applyTyping (named : resolve c (c.cat.get i).1.patternId = some i) (ok : EligibleIndex c.text s.mission (judgments s.trail) c.cat i r) :
    let result := LifecycleFirstFit.write ok reader receipt d
    apply c s (.typeHole r.hole.id) (.typing (c.cat.get i).1.patternId reader receipt d) =
      ⟨result.1, s.trail ++ result.2.map EntryOn.typing⟩ := by
  let h : ∃ t, EligibleIndex c.text s.mission (judgments s.trail) c.cat i t ∧ t.hole.id = r.hole.id := ⟨r,ok,rfl⟩
  simp only [apply,named,dif_pos h]
  have same (t : Row) (e : EligibleIndex c.text s.mission (judgments s.trail) c.cat i t) (id : t.hole.id = r.hole.id) :
      LifecycleFirstFit.write e reader receipt d = LifecycleFirstFit.write ok reader receipt d := by
    have eq := ok.unique t e.listed id
    subst t
    rfl
  rw [same _ h.choose_spec.1 h.choose_spec.2]

theorem refusedTyping (named : resolve c (c.cat.get i).1.patternId = some i) (id : String)
    (bad : ¬ ∃ t, EligibleIndex c.text s.mission (judgments s.trail) c.cat i t ∧ t.hole.id = id) :
    let v := VerdictOn.typing (c.cat.get i).1.patternId reader receipt d
    apply c s (.typeHole id) v = {s with trail := s.trail ++
      [.rejected (.typeHole id) .ineligible (rendered (c.cat.get i).1 reader receipt d)]} := by
  simp only [apply,named,dif_neg bad]

theorem typingPattern (named : resolve c (c.cat.get i).1.patternId = some i) (id : String) (b : TypingBreadcrumb)
    (added : (apply c s (.typeHole id) (.typing (c.cat.get i).1.patternId reader receipt d)).trail =
      s.trail ++ [.typing b]) :
    b.Valid ∧ b.observation.pattern = some ((c.cat.get i).1.patternId,(c.cat.get i).1.patternHash) := by
  by_cases h : ∃ t, EligibleIndex c.text s.mission (judgments s.trail) c.cat i t ∧ t.hole.id = id
  · obtain ⟨t,ok,rfl⟩ := h
    rw [applyTyping c reader receipt d named ok] at added
    simp only [LifecycleFirstFit.write,List.map_cons,List.map_nil,List.append_cancel_left_eq,
      List.cons.injEq,EntryOn.typing.injEq, and_true] at added
    subst b
    exact ⟨LifecycleFirstFit.validWrite ok reader receipt d,rfl⟩
  · rw [refusedTyping c reader receipt d named id h] at added
    simp at added
end Typing

def click (s : SavedOn V) (v : VerdictOn V) : SavedOn V := apply c s (choose c s) v

def next (s : SavedOn V) (v : VerdictOn V) : ViewOn V :=
  {c with cat := proposed s (choose c s) v ++ c.cat}

theorem writes (s : SavedOn V) (id : String) (moves : List (MoveFor V))
    (chosen : choose c s = .writePattern id) :
    (next c s (.supply moves)).cat = additions s id moves ++ c.cat ∧
    click c s (.supply moves) = if additions s id moves = [] then
      {s with trail := s.trail ++ [.rejected (.writePattern id) .noUsablePattern (supplied moves)]} else s := by
  simp [click,next,chosen,apply,proposed]

theorem nextFit (s : SavedOn V) (id : String) (moves : List (MoveFor V))
    (chosen : choose c s = .writePattern id) (j : Index (additions s id moves)) (r : Row)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (additions s id moves) j r) :
    ∃ i, EligibleIndex c.text (click c s (.supply moves)).mission
      (judgments (click c s (.supply moves)).trail) (next c s (.supply moves)).cat i r := by
  have ne : additions s id moves ≠ [] := fun e => by simp [Index,e] at j; exact Fin.elim0 j
  rw [(writes c s id moves chosen).1,(writes c s id moves chosen).2,if_neg ne]
  refine ⟨LifecycleFirstFit.appended c.cat j, LifecycleFirstFit.transfer ok ?_⟩
  simp [LifecycleFirstFit.appended,List.get_eq_getElem,List.getElem_append_left j.isLt]

theorem clickTyping {s : SavedOn V} {i : Index c.cat} {r : Row}
    (named : resolve c (c.cat.get i).1.patternId = some i)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) c.cat i r)
    (chosen : choose c s = .typeHole r.hole.id)
    (reader : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let result := LifecycleFirstFit.write ok reader receipt d
    click c s (.typing (c.cat.get i).1.patternId reader receipt d) =
      ⟨result.1, s.trail ++ result.2.map EntryOn.typing⟩ := by
  rw [click, chosen]
  exact applyTyping c reader receipt d named ok

theorem clickRefused {s : SavedOn V} {i : Index c.cat}
    (named : resolve c (c.cat.get i).1.patternId = some i)
    {id : String} (chosen : choose c s = .typeHole id)
    (bad : ¬ ∃ t, EligibleIndex c.text s.mission (judgments s.trail) c.cat i t ∧ t.hole.id = id)
    (reader : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let v := VerdictOn.typing (c.cat.get i).1.patternId reader receipt d
    click c s v = {s with trail := s.trail ++
      [.rejected (.typeHole id) .ineligible (rendered (c.cat.get i).1 reader receipt d)]} := by
  dsimp only
  rw [click, chosen]
  exact refusedTyping c reader receipt d named id bad

/-- A run of judged refusals, recording the index used by each click. -/
inductive Refusals (text : String) (cat : Catalogue V) : SavedOn V → List (Index cat) → Prop where
  | nil (s : SavedOn V) : Refusals text cat s []
  | cons {s i r is} (ok : EligibleIndex text s.mission (judgments s.trail) cat i r)
      (named : resolve ⟨text,cat⟩ (cat.get i).1.patternId = some i)
      (chosen : choose ⟨text,cat⟩ s = .typeHole r.hole.id) (reader : Finset V → HoleStatement) (receipt : String)
      (rest : Refusals text cat (click ⟨text,cat⟩ s (.typing (cat.get i).1.patternId reader receipt .inadequate)) is) :
      Refusals text cat s (i :: is)

theorem afterRefusal {s : SavedOn V} {text : String} {cat : Catalogue V} {i : Index cat} {r : Row}
    (ok : EligibleIndex text s.mission (judgments s.trail) cat i r)
    (named : resolve ⟨text,cat⟩ (cat.get i).1.patternId = some i)
    (chosen : choose ⟨text,cat⟩ s = .typeHole r.hole.id)
    (reader : Finset V → HoleStatement) (receipt : String) (j : Index cat) (t : Row) :
    let a := click ⟨text,cat⟩ s (.typing (cat.get i).1.patternId reader receipt .inadequate)
    EligibleIndex text a.mission (judgments a.trail) cat j t ↔
      EligibleIndex text s.mission (judgments s.trail) cat j t ∧
        LifecycleFirstFit.question (cat.get j).1 ≠ LifecycleFirstFit.question (cat.get i).1 := by
  dsimp only
  rw [clickTyping _ named ok chosen]
  rw [(LifecycleFirstFit.rejectedWrite ok reader receipt).1]
  simp only [List.map_cons,List.map_nil,judgments,List.filterMap_append,List.filterMap_cons,List.filterMap_nil]
  by_cases same : LifecycleFirstFit.question (cat.get j).1 = LifecycleFirstFit.question (cat.get i).1
  · exact iff_of_false (LifecycleFirstFit.refusedAgain ok reader receipt j same t) (fun h => h.2 same)
  · exact (LifecycleFirstFit.otherQuestion ok reader receipt j same t).trans (and_iff_left same).symm

theorem refusalBound {text : String} {cat : Catalogue V} {s : SavedOn V} {is : List (Index cat)}
    (run : Refusals text cat s is) : is.length ≤ cat.length := by
  have inv : is.Nodup ∧ ∀ j ∈ is, ∃ t, EligibleIndex text s.mission (judgments s.trail) cat j t := by
    induction run with
    | nil => simp
    | @cons s i r is ok named chosen reader receipt rest ih =>
      have old (j) (hj : j ∈ is) : ∃ t, EligibleIndex text s.mission (judgments s.trail) cat j t ∧
          LifecycleFirstFit.question (cat.get j).1 ≠ LifecycleFirstFit.question (cat.get i).1 := by
        obtain ⟨t,ht⟩ := ih.2 j hj
        exact ⟨t,(afterRefusal ok named chosen reader receipt j t).mp ht⟩
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_,ih.1⟩,?_⟩
      · obtain ⟨_,_,ne⟩ := old i h
        exact ne rfl
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact ⟨r,ok⟩
        · obtain ⟨t,ht,_⟩ := old j hj
          exact ⟨t,ht⟩
  rw [← List.toFinset_card_of_nodup inv.1]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem rowBound {text : String} {cat : Catalogue V} {s : SavedOn V} {is : List (Index cat)}
    (run : Refusals text cat s is) :
    is.length ≤ (s.mission.rows.filter fun t => decide (t.hole.typing = .untyped)).length * cat.length := by
  cases run with
  | nil => simp
  | @cons s i r is ok named chosen reader receipt rest =>
    have pos : 0 < (s.mission.rows.filter fun t => decide (t.hole.typing = .untyped)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨ok.listed, decide_eq_true ok.untyped⟩)
    exact (refusalBound (.cons ok named chosen reader receipt rest)).trans
      (Nat.le_mul_of_pos_left _ pos)

theorem clickPattern (s : SavedOn V) (i : Index c.cat)
    (named : resolve c (c.cat.get i).1.patternId = some i)
    (reader : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict) (b : TypingBreadcrumb)
    (added : (click c s (.typing (c.cat.get i).1.patternId reader receipt d)).trail = s.trail ++ [.typing b]) :
    b.Valid ∧ b.observation.pattern = some ((c.cat.get i).1.patternId,(c.cat.get i).1.patternHash) := by
  unfold click at added
  generalize choose c s = a at added
  cases a with
  | typeHole id => exact typingPattern c reader receipt d named id b added
  | done => have h := congrArg List.length added; simp [apply] at h
  | writePattern _ => simp [apply] at added
  | _ => simp [apply] at added

theorem fillKeeps (s : SavedOn V) (wf : LifecycleFirstFit.DistinctGoals s.mission)
    (r : Row) (e : EntryOn V) (source : Row) (listed : source ∈ s.mission.rows)
    (scope : source.scope = .inScope) (key : r.hole.id = source.hole.id) :
    LifecycleFirstFit.DistinctGoals (writeFill s r e).mission := by
  let f (t : Row) := if t.hole.id = r.hole.id then r else t
  intro t ht st u hu su ne
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  change s.mission.wantOf (f x).hole.id ≠ s.mission.wantOf (f y).hole.id
  change f x ≠ f y at ne
  by_cases ex : x.hole.id = r.hole.id <;> by_cases ey : y.hole.id = r.hole.id
  · exact (ne (by simp [f,ex,ey])).elim
  · simp [f,ex,ey] at ne ⊢
    rw [key] at ey ⊢
    exact wf source listed scope y hy (by simpa [f,ey,key] using su) (fun h => ey (congrArg (·.hole.id) h.symm))
  · simp [f,ex,ey] at ne ⊢
    rw [key] at ex ⊢
    exact wf x hx (by simpa [f,ex,key] using st) source listed scope (fun h => ex (congrArg (·.hole.id) h))
  · simp [f,ex,ey] at ne ⊢
    exact wf x hx (by simpa [f,ex] using st) y hy (by simpa [f,ey] using su) ne

theorem clickKeeps (s : SavedOn V) (wf : LifecycleFirstFit.DistinctGoals s.mission)
    (v : VerdictOn V) : LifecycleFirstFit.DistinctGoals (click c s v).mission := by
  unfold click
  generalize choose c s = act
  cases act <;> cases v <;> simp only [apply] <;> try exact wf
  · split
    · exact wf
    · split
      · rename_i h
        exact LifecycleFirstFit.keepsGoals h.choose_spec.1 _ _ wf _
      · exact wf
  · split <;> exact wf
  · split
    · exact wf
    · split
      · rename_i r hr ok
        apply fillKeeps _ wf _ _ r ok.1.1.1 ok.1.1.2
        split <;> rfl
      · exact wf

theorem click_total (s : SavedOn V) (v : VerdictOn V) : ∃ t, click c s v = t := ⟨_, rfl⟩

theorem done_stays (s : SavedOn V) (h : delivered s = true) (v : VerdictOn V) :
    choose c s = .done ∧ click c s v = s := by simp [click, choose_eq, h, apply]

def retryG : ℝ := 9/50 * Real.log (27/40) + 41/50 * Real.log (123/10) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem retryScore : (direct (1/10)).expectedFreeEnergy obs attemptPolicy 0 = ↑retryG := by
  unfold direct base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (div_pos (LifecycleHoleAttemptModel.positive o) (by norm_num)).ne' h)]
  simp (disch := decide) [retryG, attemptPrediction, M, forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref,
    LifecycleHoleAttemptModel.provisionalPreference, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  norm_cast
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one]
  ring

theorem retryOrder : retryG < stopG := by
  unfold retryG stopG
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 27/40 by norm_num)
  have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10/9 by norm_num)
  have c := Real.log_le_sub_one_of_pos (show (0:ℝ) < 41/50 by norm_num)
  have d := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at b
  rw [show (41/50:ℝ) = (123/10)/15 by norm_num, Real.log_div (by norm_num) (by norm_num)] at c
  rw [show (5/4:ℝ) = 10 / 2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at d
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one,
    Real.log_div (show (9:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num)]
  norm_num at d
  have f := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16/15 by norm_num)
  rw [show (16/15:ℝ) = 2^4 / 15 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at f
  norm_num at f
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem half : direct (1/2) = base provisional := by
  unfold direct
  congr 1
  simp [provisional]
  norm_num

def Wins (s : SavedOn V) (a : Action) (g : ℝ) : Prop :=
  choose c s = a ∧ G c s (idle c s) = ↑stopG ∧ g < stopG ∧
  ∀ w : Work c s, w.val = a → G c s w = ↑g

theorem two (s : SavedOn V) (a : Action) (h : delivered s = false)
    (ha : actions c s = {a, .stop}) (hc : channel a = .attempt)
    (hp : prior s a = 1/2 ∨ prior s a = 1/10) :
    Wins c s a (if prior s a = 1/2 then typeG else retryG) := by
  let w : Work c s := ⟨a, by simp [ha]⟩
  have stop : G c s (idle c s) = ↑stopG := by
    rw [directG, show prior s (idle c s).val = 1/2 from rfl, half]
    rw [← (LifecycleFirstStep.scores Example.single).2, LifecycleFirstStep.projection]
    rfl
  have work (u : Work c s) (hu : u.val = a) : G c s u = ↑(if prior s a = 1/2 then typeG else retryG) := by
    rw [directG, hu, hc]
    rcases hp with p | p
    · rw [p, if_pos rfl, half, ← (LifecycleFirstStep.scores Example.single).1, LifecycleFirstStep.projection]
      rfl
    · rw [p, if_neg (by norm_num)]
      exact retryScore
  have lt : (if prior s a = 1/2 then typeG else retryG) < stopG := by
    split
    · exact LifecycleFirstStep.order
    · exact retryOrder
  refine ⟨chooses c s h w ?_, stop, lt, work⟩
  intro u ne
  have eq : u = idle c s := by
    apply Subtype.ext
    have mem := Eq.mp (congrArg (fun t : Finset Action => u.val ∈ t) ha) u.property
    exact (Finset.mem_insert.mp mem).resolve_left (fun e => ne (Subtype.ext e)) |> Finset.mem_singleton.mp
  rw [eq, stop, work w rfl, EReal.coe_lt_coe_iff]
  exact lt

def state (x : StartInput) (k : HoleTyping) (b : ℚ) (l : List Entry) : Saved :=
  ⟨{ start x with
      rows := [{ row x with hole := { (row x).hole with typing := k }, belief := some b }]
      wantOf := if k = .untyped then (start x).wantOf else Function.update (start x).wantOf "initial" {()} }, l⟩

theorem fillChoice (c : View) (x : StartInput) (q : String) (b : ℚ) (l : List Entry) (h : b = 1/2 ∨ b = 1/10) :
    Wins c (state x (.typed q) b l) (.attemptFill "initial") (if b = 1/2 then typeG else retryG) := by
  have p : prior (state x (.typed q) b l) (.attemptFill "initial") = b := by simp [prior, state, row]
  rw [← p]
  refine two c _ _ ?_ ?_ rfl ?_
  · simp [delivered, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start]
  · simp [actions, menu, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start, CanWork, canFill, Available]
    exact Finset.pair_comm _ _
  · rw [p]; exact h

def evidence (v : ObservationValue) : HoleObservation :=
  { LifecycleTurn.Examples.obs (9/10) (by norm_num) (by norm_num) with holeId := "initial", value := v }

/-- The synthetic mission says "Name required." The only fact is cited
as the obstacle, and the reader supplies the statement for its THEN. -/
def passage := "Name required."

def patternOn (x : StartInput) (v : V) : FittedPattern V where
  patternId := "name"
  patternHash := "name-v1"
  reading := x.text
  rowId := "initial"
  square := ⟨∅,{v},∅,{v},∅,1,zero_le_one,le_rfl⟩
  cite _ _ := ⟨0,14⟩
  fitter := "author"
  judge := "judge"
  tension _ _ _ := True
  ground _ _ _ _ := True
  result _ _ _ _ _ := True

def pattern (x : StartInput) := patternOn x ()

def catalogue (x : StartInput) : Catalogue Unit := [(pattern x,.fits)]
def seen (x : StartInput) : View := ⟨passage,catalogue x⟩
def proposal (x : StartInput) (q : String) (v : TypingVerdict) : Verdict :=
  VerdictOn.typing (pattern x).patternId (fun _ => q) "adequacy-review" v

def judge (x : StartInput) (q : String) (v : TypingVerdict) :=
  LifecycleFirstFit.breadcrumb (row x) (pattern x) (fun _ => q) "adequacy-review" v

theorem eligible (x : StartInput) (l : List Entry)
    (fresh : LifecycleFirstFit.openQuestion (pattern x) (judgments l)) :
    EligibleIndex passage (start x) (judgments l) (catalogue x) ⟨0,by simp [catalogue]⟩ (row x) := by
  have cited : LifecycleFirstFit.Cited passage (row x) (pattern x) := by
    refine ⟨rfl,rfl,?_,by simp [pattern, patternOn],by simp [pattern, patternOn],by simp [pattern, patternOn]⟩
    intro _ _
    change 0 < 14 ∧ 14 ≤ passage.utf8ByteSize
    decide +kernel
  have fit := (LifecycleFirstFit.start_has_fit x (pattern x) cited
    ⟨⟨(),by simp [pattern, patternOn]⟩,trivial,trivial,trivial⟩).1
  exact ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,fit,
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,fit.2.2.2.2.1,fresh,fun t ht _ ne => (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim⟩

theorem askChoice (c : View) (x : StartInput) (l : List Entry) :
    Wins c (state x .untyped (1/2) l) (offer c (state x .untyped (1/2) l) (row x)) typeG := by
  have h := two c (state x .untyped (1/2) l) (offer c (state x .untyped (1/2) l) (row x)) (by simp [delivered, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start])
    (by simp [actions, menu, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start, CanWork, canFill, Available]; exact Finset.pair_comm _ _) (by unfold offer; split <;> rfl) (by unfold offer; split <;> exact .inl rfl)
  rw [show prior (state x .untyped (1/2) l) (offer c (state x .untyped (1/2) l) (row x)) = 1/2 by
    unfold offer; split <;> rfl,if_pos rfl] at h
  exact h

theorem typingChoice (x : StartInput) (l : List Entry)
    (openQ : LifecycleFirstFit.openQuestion (pattern x) (judgments l)) :
    Wins (seen x) (state x .untyped (1/2) l) (.typeHole "initial") typeG := by
  have ok := eligible x l openQ
  have eq : offer (seen x) (state x .untyped (1/2) l) (row x) = .typeHole "initial" :=
    if_pos ⟨_,ok⟩
  rw [← eq]
  exact askChoice _ x l

theorem typeClick (x : StartInput) (q : String) (l : List Entry) (v : TypingVerdict)
    (fresh : LifecycleFirstFit.openQuestion (pattern x) (judgments l)) :
    click (seen x) (state x .untyped (1/2) l) (proposal x q v) =
      state x (if v = .adequate then .typed q else .untyped) (1/2) (l ++ [.typing (judge x q v)]) := by
  rw [click, (typingChoice x l fresh).1]
  exact (applyTyping (seen x) (s := state x .untyped (1/2) l) (fun _ => q) "adequacy-review" v rfl
    (eligible x l fresh)).trans (by cases v <;> rfl)

theorem fillClick (c : View) (x : StartInput) (q : String) (l : List Entry) (v : ObservationValue) :
    click c (state x (.typed q) (1/2) l) (.fill q (evidence v)) =
      state x (if v = .passingWitness then .filled q else .typed q) (update (1/2) v)
        (l ++ [.fill q (evidence v) (1/2) (update (1/2) v)]) := by
  rw [click, (fillChoice c _ _ _ _ (.inl rfl)).1]
  cases v <;> simp [apply, state, row, canFill, Available, writeFill, evidence, JudgeIndependent,
    provisional, LifecycleTurn.Examples.obs, show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def first (x : StartInput) (q : String) := click (seen x) (resume x none) (proposal x q .adequate)
def second (x : StartInput) (q : String) := click (seen x) (first x q) (.fill q (evidence .passingWitness))

theorem run_two (x : StartInput) (q : String) :
    Wins (seen x) (resume x none) (.typeHole "initial") typeG ∧
    first x q = state x (.typed q) (1/2) [.typing (judge x q .adequate)] ∧
    typingBelief (first x q) "initial" = 9/10 ∧ delivered (first x q) = false ∧
    Wins (seen x) (first x q) (.attemptFill "initial") typeG ∧
    second x q = state x (.filled q) (9/10) [.typing (judge x q .adequate),
      .fill q (evidence .passingWitness) (1/2) (9/10)] ∧ delivered (second x q) = true := by
  have one : first x q = state x (.typed q) (1/2) [.typing (judge x q .adequate)] :=
    typeClick x q [] .adequate (by simp [LifecycleFirstFit.openQuestion, judgments])
  have two : second x q = state x (.filled q) (9/10) [.typing (judge x q .adequate),
      .fill q (evidence .passingWitness) (1/2) (9/10)] := by
    rw [second, one, fillClick]
    norm_num [update, provisional, LifecycleTurn.Examples.instrument]
  rw [one, two]
  exact ⟨typingChoice x [] (by simp [LifecycleFirstFit.openQuestion,judgments]), rfl, by norm_num [typingBelief, state, judge, LifecycleFirstFit.breadcrumb, LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal, pattern, patternOn, row, provisional, LifecycleTurn.Examples.instrument], by simp [delivered, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start],
    by simpa using fillChoice (seen x) x q (1/2) [.typing (judge x q .adequate)] (.inl rfl), rfl, by simp [delivered, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start]⟩

theorem oneRefusal (x : StartInput) (q : String) :
    Refusals passage (catalogue x) (resume x none) [⟨0,by simp [catalogue]⟩] :=
  .cons (eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments]))
    rfl (typingChoice x [] (by simp [LifecycleFirstFit.openQuestion,judgments])).1 (fun _ => q) "adequacy-review" (.nil _)

theorem exhausted (x : StartInput) (q : String) (extra : List Entry) (h : judgments extra = []) :
    let a := state x .untyped (1/2) (.typing (judge x q .inadequate) :: extra)
    let v := proposal x q .adequate
    choose (seen x) a = .writePattern "initial" ∧
    click (seen x) a v = {a with trail := a.trail ++
      [.rejected (.writePattern "initial") .wrongAction (rendered (pattern x) (fun _ => q) "adequacy-review" .adequate)]} ∧
    LifecycleFirstFit.NoEligibleIndex passage a.mission (judgments a.trail) (catalogue x) ∧
    LifecycleFirstFit.CitedFit passage (LifecycleFirstFit.facts a.mission)
      (a.mission.wantOf (row x).hole.id) (row x) (pattern x) .fits := by
  let a := state x .untyped (1/2) (.typing (judge x q .inadequate) :: extra)
  have ok := eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments])
  have gap : LifecycleFirstFit.NoEligibleIndex passage a.mission (judgments a.trail) (catalogue x) := by
    intro i r e
    have zero : i = ⟨0,by simp [catalogue]⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    have eq : judgments a.trail = [judge x q .inadequate] := by
      change _ :: judgments extra = _
      rw [h]
    rw [eq] at e
    exact LifecycleFirstFit.refusedAgain ok (fun _ => q) "adequacy-review" _ rfl r e
  have eq : offer (seen x) a (row x) = .writePattern "initial" :=
    if_neg fun ⟨i,e⟩ => gap i _ e
  have choice := (askChoice (seen x) x a.trail).1
  change choose (seen x) a = offer (seen x) a (row x) at choice
  rw [eq] at choice
  exact ⟨choice,by rw [click,choice]; rfl,gap,ok.fit⟩

def alternative (x : StartInput) := { pattern x with patternId := "name-alt" }
def enlarged (x : StartInput) : View := ⟨passage,(alternative x,.fits) :: catalogue x⟩
def retry (x : StartInput) (q : String) : Verdict :=
  VerdictOn.typing (alternative x).patternId
    (fun _ => q) "adequacy-review" .adequate

theorem reopened (x : StartInput) (q : String) (extra : List Entry) (h : judgments extra = []) :
    let l : List Entry := .typing (judge x q .inadequate) :: extra
    let a := state x .untyped (1/2) l
    let cat : Catalogue Unit := (alternative x,.fits) :: catalogue x
    EligibleIndex passage a.mission (judgments a.trail) cat ⟨0,by simp [cat]⟩ (row x) ∧
    choose (enlarged x) a = .typeHole "initial" ∧
    click (enlarged x) a (retry x q) = state x (.typed q) (1/2) (l ++ [.typing (LifecycleFirstFit.breadcrumb
      (row x) (alternative x) (fun _ => q) "adequacy-review" .adequate)]) := by
  let l : List Entry := .typing (judge x q .inadequate) :: extra
  let a := state x .untyped (1/2) l
  have ok := eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments])
  have other : EligibleIndex passage a.mission (judgments a.trail) [(alternative x,.fits)] ⟨0,by simp⟩ (row x) :=
    ⟨ok.listed,ok.unique,ok.untyped,ok.fit,ok.work,ok.outstanding,by
      change LifecycleFirstFit.openQuestion (alternative x) (judge x q .inadequate :: judgments extra)
      rw [h]
      simp [LifecycleFirstFit.openQuestion,judge,LifecycleFirstFit.asked,
        LifecycleFirstFit.question,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,alternative,pattern,patternOn],ok.distinct⟩
  have result := (LifecycleFirstFit.newPattern_then_fit (exhausted x q extra h).2.2.1 other).2.2
  have choice := (askChoice (enlarged x) x l).1
  change choose (enlarged x) a = offer (enlarged x) a (row x) at choice
  rw [show offer (enlarged x) a (row x) = .typeHole "initial" from if_pos ⟨_,result⟩] at choice
  exact ⟨result,choice,(clickTyping (enlarged x) (s := a) rfl result choice _ _ _).trans rfl⟩

def supply (x : StartInput) : Verdict :=
  .supply [.newPattern ({alternative x with patternHash := "name-v2"},.fits)]

theorem threeClicks (x : StartInput) (q : String) :
    let s := resume x none
    let a := click (seen x) s (proposal x q .inadequate)
    let b := click (seen x) a (supply x)
    let c' := next (seen x) a (supply x)
    choose (seen x) s = .typeHole "initial" ∧
    a = state x .untyped (1/2) [.typing (judge x q .inadequate)] ∧
    choose (seen x) a = .writePattern "initial" ∧ b = a ∧
    c'.cat = ({alternative x with patternHash := "name-v2"},.fits) :: catalogue x ∧
    choose c' b = .typeHole "initial" ∧
    (click c' b (retry x q)).mission.rows =
      [{row x with hole := {(row x).hole with typing := .typed q}}] := by
  let l : List Entry := [.typing (judge x q .inadequate)]
  let a := state x .untyped (1/2) l
  let p := {alternative x with patternHash := "name-v2"}
  let view : View := ⟨passage,(p,.fits) :: catalogue x⟩
  have openQ : LifecycleFirstFit.openQuestion (pattern x) [] := by simp [LifecycleFirstFit.openQuestion]
  have first := typeClick x q [] .inadequate openQ
  have choice := (exhausted x q [] (by simp [judgments])).1
  have added : additions a "initial" [.newPattern (p,.fits)] = [(p,.fits)] := by
    have ok : usable a "initial" p := by
      simp [usable,a,l,state,judgments,p,alternative,row,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,patternOn]
    simp [additions,ok]
  have step := writes (seen x) a "initial" [.newPattern (p,.fits)] choice
  rw [added,if_neg (List.cons_ne_nil _ _)] at step
  have viewEq : next (seen x) a (supply x) = view := by
    exact congrArg (ViewOn.mk passage) step.1
  have old := eligible x [] openQ
  have ok : EligibleIndex passage a.mission (judgments a.trail) [(p,.fits)] ⟨0,by simp⟩ (row x) :=
    ⟨old.listed,old.unique,old.untyped,old.fit,old.work,old.outstanding,by
      simp [LifecycleFirstFit.openQuestion,judgments,a,l,state,judge,LifecycleFirstFit.asked,
        LifecycleFirstFit.question,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,p,alternative,pattern,patternOn],old.distinct⟩
  have fit := (LifecycleFirstFit.newPatterns_then_fit (exhausted x q [] (by simp [judgments])).2.2.1 _ ok).2.2
  have win : choose view a = .typeHole "initial" := by
    have h := (askChoice view x l).1
    change choose view a = offer view a (row x) at h
    rw [h]
    exact if_pos ⟨_,fit⟩
  dsimp only
  rw [show resume x none = state x .untyped (1/2) [] from rfl,
    show click (seen x) (state x .untyped (1/2) []) (proposal x q .inadequate) = a from first]
  rw [viewEq,show click (seen x) a (supply x) = a from step.2]
  exact ⟨(typingChoice x [] openQ).1,rfl,choice,rfl,rfl,win,
    congrArg (fun z => z.mission.rows) (clickTyping view (s := a) rfl fit win (fun _ => q) "adequacy-review" .adequate)⟩

theorem renamed (x : StartInput) (q : String) :
    let a := state x .untyped (1/2) [.typing (judge x q .inadequate)]
    let v : Verdict := .supply [.newPattern (alternative x,.fits)]
    next (seen x) a v = seen x ∧
    click (seen x) a v = {a with trail := a.trail ++
      [.rejected (.writePattern "initial") .noUsablePattern (supplied [.newPattern (alternative x,.fits)])]} := by
  dsimp only
  have choice := (exhausted x q [] (by simp [judgments])).1
  rw [next,click,choice]
  have bad : ¬ usable (state x .untyped (1/2) [.typing (judge x q .inadequate)]) "initial" (alternative x) := by
    simp [usable,state,judgments,alternative,row,judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,patternOn]
  simp [proposed,apply,additions,bad,-one_div]

theorem run_rejected (x : StartInput) (q : String) :
    let a := click (seen x) (resume x none) (proposal x q .inadequate)
    let b := click (enlarged x) a (retry x q)
    let c := click (enlarged x) b (.fill q (evidence .passingWitness))
    choose (seen x) a = .writePattern "initial" ∧ c.trail.length = 3 ∧ delivered c = true := by
  dsimp only
  rw [show resume x none = state x .untyped (1/2) [] from rfl]
  rw [typeClick x q [] .inadequate (by simp [LifecycleFirstFit.openQuestion,judgments])]
  simp only [show TypingVerdict.inadequate ≠ .adequate by decide, if_false,List.nil_append]
  rw [(reopened x q [] (by simp [judgments])).2.2,fillClick,(exhausted x q [] (by simp [judgments])).1]
  simp [delivered, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start]

theorem run_failed_fill (x : StartInput) (q : String) :
    let f := click (seen x) (first x q) (.fill q (evidence .recordedMismatch))
    f = state x (.typed q) (1/10) [.typing (judge x q .adequate),
      .fill q (evidence .recordedMismatch) (1/2) (1/10)] ∧
    Wins (seen x) f (.attemptFill "initial") retryG := by
  dsimp only
  rw [(run_two x q).2.1, fillClick]
  norm_num [update,provisional,LifecycleTurn.Examples.instrument,show ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  simpa using fillChoice (seen x) x q (1/10) [.typing (judge x q .adequate),
    .fill q (evidence .recordedMismatch) (1/2) (1/10)] (.inr rfl)

theorem unnamed_run (q : String) :
    (startingHole Example.unnamed).2 = .nameBenefit ∧
    (second Example.unnamed q).mission.rows =
      [{ row Example.unnamed with hole := { (row Example.unnamed).hole with typing := .filled q }, belief := some (9/10) }] ∧ delivered (second Example.unnamed q) = true := by
  rw [(run_two Example.unnamed q).2.2.2.2.2.1]
  exact ⟨rfl, rfl, by simp [delivered, settled, LifecycleFirstFit.facts, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start]⟩

theorem wrong_hole (x : StartInput) (q : String) (o : HoleObservation) (h : o.holeId ≠ "initial") :
    let v := VerdictOn.fill q o
    click (seen x) (first x q) v = { first x q with trail := (first x q).trail ++ [.rejected (.attemptFill "initial") .wrongRow (.fill q o)] } := by
  dsimp only
  rw [click, (run_two x q).2.2.2.2.1.1, (run_two x q).2.1]
  simp [apply, state, row, h]

/-- A filled row owing the sole fact blocks every index, even on a different row. -/
theorem sharedGoal (s : Saved) (t : Row) (listed : t ∈ s.mission.rows)
    (filled : LifecycleHoleContext.Filled t) (goal : () ∈ s.mission.wantOf t.hole.id)
    (text : String) (cat : Catalogue Unit) (i : Index cat) (r : Row) :
    ((s.mission.wantOf r.hole.id).Nonempty → settled s r) ∧ ¬ EligibleIndex text s.mission (judgments s.trail) cat i r := by
  have held : ∀ v, v ∈ (LifecycleFirstFit.facts s.mission).holds := by
    intro v
    cases v
    exact LifecycleHoleContext.held.mpr (.inr ⟨t,listed,filled,goal⟩)
  exact ⟨fun ne => .inr ⟨ne,fun v _ => held v⟩,fun ok => ok.outstanding (fun v _ => held v)⟩

def twoRows : Saved :=
  let x := Example.single
  let a := row x
  let done := { a with hole := { a.hole with typing := .filled "checked" } }
  let pending := { a with hole := { a.hole with id := "other" } }
  ⟨{ start x with rows := [done,pending], wantOf := fun _ => {()} },[]⟩

theorem blockedSecond (text : String) (cat : Catalogue Unit) (i : Index cat)
    (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let v := VerdictOn.typing (cat.get i).1.patternId reader receipt d
    actions ⟨text,cat⟩ twoRows = {.stop} ∧ choose ⟨text,cat⟩ twoRows = .done ∧
    (∀ r, ¬ EligibleIndex text twoRows.mission (judgments twoRows.trail) cat i r) ∧
    click ⟨text,cat⟩ twoRows v = twoRows ∧ delivered (click ⟨text,cat⟩ twoRows v) = true := by
  have done : delivered twoRows = true := by
    simp [delivered,settled,twoRows,row,LifecycleFirstFit.facts,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
  have blocked (r : Row) := sharedGoal twoRows _ (List.mem_cons_self (l := _))
    ⟨rfl,"checked",rfl⟩ (by simp [twoRows]) text cat i r
  dsimp only
  rw [(done_stays ⟨text,cat⟩ twoRows done (VerdictOn.typing (cat.get i).1.patternId reader receipt d)).2]
  refine ⟨?_,(done_stays ⟨text,cat⟩ twoRows done (VerdictOn.typing (cat.get i).1.patternId reader receipt d)).1,fun r => (blocked r).2,rfl,done⟩
  simp [actions,menu,twoRows,row,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff]

namespace Covered
open LifecycleFirstFit.Example (input text other)
open SituatedTypingChoice.Forecast (cat a)

def initial : SavedOn (Fin 3) := ⟨LifecycleFirstFit.Example.two,[]⟩
def read (_ : Finset (Fin 3)) := "Check both facts"
def library : ViewOn (Fin 3) := ⟨text,cat⟩
def offer := VerdictOn.typing (library.cat.get a).1.patternId read "review" .adequate
def typed := click library initial offer
def filled := click library typed (.fill (read ∅) (evidence .passingWitness))

theorem ties (first : choose library initial = .typeHole "initial") :
    let tied (s : SavedOn (Fin 3)) (x y : Action) :=
      actions library s = {x,y,.stop} ∧ ∀ w : Work library s, ∀ u : Work library s, w.val = x → u.val = y →
        G library s w = G library s u ∧ G library s w < G library s (idle library s)
    tied initial (.typeHole "initial") (.writePattern "other") ∧
    tied typed (.attemptFill "initial") (.writePattern "other") := by
  have eq := clickTyping library (s := initial) rfl SituatedTypingChoice.Forecast.eligible.1 first read "review" .adequate
  have score (s : SavedOn (Fin 3)) (w : Work library s) (h : prior s w.val = 1/2)
      (c : channel w.val = .attempt) : G library s w = ↑typeG ∧ G library s w < G library s (idle library s) := by
    have g : G library s w = ↑typeG := by
      rw [directG,h,c,half,← (LifecycleFirstStep.scores input).1,LifecycleFirstStep.projection]
      rfl
    refine ⟨g,?_⟩
    have stop : G library s (idle library s) = ↑stopG := by
      rw [directG,show prior s (idle library s).val = 1/2 from rfl,half,
        ← (LifecycleFirstStep.scores input).2,LifecycleFirstStep.projection]
      rfl
    rw [g,stop,EReal.coe_lt_coe_iff]
    exact LifecycleFirstStep.order
  have pair (s : SavedOn (Fin 3)) (w u : Work library s) (h : prior s w.val = 1/2)
      (c : channel w.val = .attempt) (h' : prior s u.val = 1/2) (c' : channel u.val = .attempt) :=
    And.intro ((score s w h c).1.trans (score s u h' c').1.symm) (score s w h c).2
  have no (s : SavedOn (Fin 3)) : LifecycleClick.offer library s other = .writePattern "other" := by
    apply if_neg
    rintro ⟨i,ok⟩
    have e := ok.fit.2.2.1.2.1
    change "other" = (cat.get i).1.rowId at e
    fin_cases i <;> exact (by decide : "other" ≠ "initial") e
  have yes : LifecycleClick.offer library initial (row input) = .typeHole "initial" :=
    if_pos ⟨_,SituatedTypingChoice.Forecast.eligible.1⟩
  dsimp only
  rw [typed,offer,eq]
  constructor <;> constructor
  · simp [actions,menu,settled,initial,LifecycleFirstFit.facts,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,CanWork,canFill,Available,-one_div]
    change insert Action.stop ({LifecycleClick.offer library initial (row input), LifecycleClick.offer library initial other} : Finset Action) = _
    rw [yes,no]
    ext x; simp; tauto
  · intro w u hw hu
    exact pair _ w u (by rw [hw]; rfl) (by rw [hw]; rfl) (by rw [hu]; rfl) (by rw [hu]; rfl)
  · simp [actions,menu,settled,initial,LifecycleFirstFit.facts,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.write,LifecycleFirstFit.replaceRow,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      cat,a,SituatedTypingChoice.Forecast.whole,SituatedTypingChoice.wanted,read,
      other,row,Finset.subset_iff,CanWork,canFill,Available,-one_div]
    change insert Action.stop (insert (LifecycleClick.offer library _ other) {Action.attemptFill "initial"}) = _
    rw [no]
    ext x; simp; tauto
  · intro w u hw hu
    exact pair _ w u (by rw [hw]; rfl) (by rw [hw]; rfl) (by rw [hu]; rfl) (by rw [hu]; rfl)

/-- The order from V-LEAN-58. Both work actions tie on the original priors.
The hypotheses name the two minimisers used, without resolving the ties. -/
theorem stuck (first : choose library initial = .typeHole "initial")
    (next : choose library typed = .attemptFill "initial") :
    delivered initial = false ∧ delivered typed = false ∧
    delivered filled = true ∧ choose library filled = .done ∧ actions library filled = {.stop} ∧
    other ∈ filled.mission.rows ∧ other.hole.typing = .untyped ∧
    settled filled other ∧ finish filled = {0,1} := by
  let s : SavedOn (Fin 3) := ⟨(LifecycleFirstFit.write SituatedTypingChoice.Forecast.eligible.1 read "review" .adequate).1,
    [.typing (LifecycleFirstFit.breadcrumb (row input) SituatedTypingChoice.Forecast.whole read "review" .adequate)]⟩
  have eq : typed = s := (clickTyping library (s := initial) rfl SituatedTypingChoice.Forecast.eligible.1 first read "review" .adequate).trans rfl
  rw [filled,click,next,eq]
  simp [s,initial,delivered,choose_eq,actions,menu,settled,finish,apply,writeFill,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,LifecycleFirstFit.write,
    LifecycleFirstFit.replaceRow,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,
    LifecycleFirstFit.Example.ctx0,cat,a,SituatedTypingChoice.Forecast.whole,
    LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    other,row,read,Finset.subset_iff,update,LifecycleTurn.Examples.instrument,SituatedTypingChoice.wanted]
  norm_num
  ext v
  simp [LifecycleHoleContext.held,LifecycleHoleContext.Filled]

end Covered

namespace TwoRows
open LifecycleFirstFit.Example (input other text i2 readingThen judgmentReceipt)

def done := { row input with hole := { (row input).hole with typing := .filled "checked" } }
def before : SavedOn (Fin 3) := ⟨{LifecycleFirstFit.Example.two with rows := [done,other]},[]⟩
def library : ViewOn (Fin 3) := ⟨text,LifecycleFirstFit.Example.catalogue⟩
def typing := VerdictOn.typing (library.cat.get i2).1.patternId readingThen judgmentReceipt .adequate
def typed := click library before typing

/-- Even a rejected answer names the row the pattern was for. -/
theorem wrongRow :
    apply library before (.typeHole "initial") typing =
      {before with trail := [.rejected (.typeHole "initial") .ineligible
        (rendered (library.cat.get i2).1 readingThen judgmentReceipt .adequate)]} := by
  have bad : ¬ ∃ t, EligibleIndex text before.mission [] library.cat i2 t ∧ t.hole.id = "initial" := by
    rintro ⟨t,ok,id⟩
    exact (by decide : "initial" ≠ "other") (id.symm.trans ok.fit.2.2.1.2.1)
  exact refusedTyping library readingThen judgmentReceipt .adequate rfl "initial" bad
def statement := readingThen LifecycleFirstFit.Example.second.square.thenYields
def witness := { evidence .passingWitness with holeId := "other" }
def filled := click library typed (.fill statement witness)

theorem available : EligibleIndex text before.mission [] LifecycleFirstFit.Example.catalogue i2 other := by
  have e := LifecycleFirstFit.Example.eligible2
  refine ⟨by simp [before],?_,rfl,⟨rfl,by simp [LifecycleHoleContext.Filled,other,row],
    e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,?_,?_,e.fresh,?_⟩
  · intro t h eq
    simp [before] at h
    rcases h with rfl|rfl
    · contradiction
    · rfl
  · intro h
    have d := LifecycleHoleContext.held.mp (h (show (1 : Fin 3) ∈ before.mission.wantOf other.hole.id by decide))
    simp [before,LifecycleFirstFit.Example.two,done,other,row,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      LifecycleHoleContext.Filled] at d
  · intro q
    exact ⟨⟨by simp [before],rfl⟩,by simp [other,row],rfl,rfl⟩
  · intro h
    have d := LifecycleHoleContext.held.mp (h (show (2 : Fin 3) ∈ (LifecycleFirstFit.Example.catalogue.get i2).1.square.thenYields by decide))
    simp [before,LifecycleFirstFit.Example.two,done,other,row,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      LifecycleHoleContext.Filled] at d
  · intro t ht _ ne
    simp [before] at ht
    rcases ht with rfl|rfl
    · decide +kernel
    · exact (ne rfl).elim

theorem deliveredSecond :
    Wins library before (.typeHole "other") typeG ∧ Wins library typed (.attemptFill "other") typeG ∧
    typed.mission.rows = [done,{other with hole := {other.hole with typing := .typed statement}}] ∧
    filled.mission.rows = [done,{other with hole := {other.hole with typing := .filled statement}, belief := some (9/10)}] ∧ delivered filled = true := by
  have ask : offer library before other = .typeHole "other" := if_pos ⟨_,available⟩
  have a : Wins library before (.typeHole "other") typeG := by
    have h := two library before (.typeHole "other") (by simp [delivered,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,before,done,other,row])
      (by simp [actions,menu,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,before,done,other,row,CanWork,canFill,Available,-one_div]; exact (congrArg (fun z => insert Action.stop ({z} : Finset Action)) ask).trans (Finset.pair_comm _ _))
      rfl (.inl rfl)
    simpa [prior,provisional] using h
  let s : SavedOn (Fin 3) := ⟨{before.mission with
      rows := [done,{other with hole := {other.hole with typing := .typed statement}}]
      wantOf := Function.update before.mission.wantOf "other" {2}},
      [.typing (LifecycleFirstFit.breadcrumb other LifecycleFirstFit.Example.second readingThen judgmentReceipt .adequate)]⟩
  have eq : typed = s :=
    (clickTyping library (s := before) rfl available a.1 readingThen judgmentReceipt .adequate).trans rfl
  have b : Wins library typed (.attemptFill "other") typeG := by
    rw [eq]
    have h := two library s (.attemptFill "other") (by simp [s,delivered,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,before,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,done,other,row])
      (by simp [s,actions,menu,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,before,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,done,other,row,CanWork,canFill,Available]; exact Finset.pair_comm _ _) rfl
      (by simp [s,prior,done,other,row])
    simpa [s,prior,done,other,row] using h
  refine ⟨a,b,by rw [eq],?_⟩
  rw [filled,click,b.1,eq]
  simp [s,apply,writeFill,canFill,Available,JudgeIndependent,witness,evidence,LifecycleTurn.Examples.obs,provisional,
    done,other,row,delivered,settled,LifecycleHoleContext.Filled,update,LifecycleTurn.Examples.instrument]
  norm_num
end TwoRows

/-- The trial reads the rows and their settled flags, independently of fact type. -/
theorem sameTrial (d : View) (s : SavedOn V) (t : Saved) (h : s.mission.rows = t.mission.rows)
    (flags : ∀ r ∈ s.mission.rows, settled s r ↔ settled t r)
    (offersAgree : ∀ r ∈ s.mission.rows, offer c s r = offer d t r) :
    choose c s = choose d t ∧ delivered s = delivered t ∧
    ∀ a : Work c s, ∀ b : Work d t, a.val = b.val → G c s a = G d t b := by
  have act : actions c s = actions d t := by
    unfold actions menu
    rw [← h]
    congr 2
    exact List.flatMap_congr fun r hr => by simp [flags r hr, offersAgree r hr]
  have del : delivered s = delivered t := by
    unfold delivered
    rw [← h]
    simp only [List.all_eq, decide_eq_decide, decide_eq_true_eq]
    exact forall_congr' fun r => imp_congr_ctx Iff.rfl fun hr => by simp [flags r hr]
  have scores : scoreOn s = scoreOn t := by
    obtain ⟨⟨_,rs,_,_⟩,_⟩ := s
    obtain ⟨⟨_,ts,_,_⟩,_⟩ := t
    change rs = ts at h
    subst ts
    rfl
  have equal (m n : Finset Action) (eq : m = n)
      (hs : ∃ a, ∀ b, scoreOn s m a ≤ scoreOn s m b)
      (ht : ∃ a, ∀ b, scoreOn t n a ≤ scoreOn t n b) :
      decision (delivered s) m (scoreOn s m) hs = decision (delivered t) n (scoreOn t n) ht ∧
      ∀ a : ↥m, ∀ b : ↥n, a.val = b.val → scoreOn s m a = scoreOn t n b := by
    subst n
    revert hs ht
    rw [del, scores]
    exact fun _ _ => ⟨rfl,fun _ _ e => congrArg _ (Subtype.ext e)⟩
  have eq := equal _ _ act (minimum c s) (minimum d t)
  exact ⟨eq.1,del,eq.2⟩

def oneView (x : StartInput) (v : V) : ViewOn V := ⟨passage,[(patternOn x v,.fits)]⟩
def oneProposal (x : StartInput) (v : V) (q : String) : VerdictOn V :=
  .typing (patternOn x v).patternId (fun _ => q) "adequacy-review" .adequate

theorem oneEligible (x : StartInput) (v : V) :
    EligibleIndex passage (fresh x v).mission [] [(patternOn x v,.fits)] ⟨0,by simp⟩ (row x) := by
  have outstanding : ¬ ({v} : Finset V) ⊆ (LifecycleFirstFit.facts (fresh x v).mission).holds := by
    intro h
    have d := LifecycleHoleContext.held.mp (h (Finset.mem_singleton_self v))
    simp [fresh,start,row,LifecycleHoleContext.Filled] at d
  have cited : LifecycleFirstFit.Cited passage (row x) (patternOn x v) := by
    refine ⟨rfl,rfl,?_,by simp [patternOn],by simp [patternOn],by simp [patternOn]⟩
    intro _ _
    change 0 < 14 ∧ 14 ≤ passage.utf8ByteSize
    decide +kernel
  refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,
    LifecycleFirstFit.openRow x cited ?_ ⟨⟨v,by simp [patternOn]⟩,trivial,trivial,trivial⟩,
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,outstanding,
    by simp [LifecycleFirstFit.openQuestion],fun t ht _ ne => (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim⟩
  rw [(freshGoal x v).1]
  exact outstanding

/-- The embedding sends the sole fact to v. Successful entries carry only
the original judgment or fill evidence, never a fact-type-dependent verdict. -/
theorem agreement (x : StartInput) (v : V) (q : String) :
    let a := fresh x v
    let b := click (oneView x v) a (oneProposal x v q)
    let c := click (oneView x v) b (.fill q (evidence .passingWitness))
    Wins (oneView x v) a (.typeHole "initial") typeG ∧ Wins (oneView x v) b (.attemptFill "initial") typeG ∧
    b.mission.rows = (first x q).mission.rows ∧ c.mission.rows = (second x q).mission.rows ∧
    typingBelief b "initial" = typingBelief (first x q) "initial" ∧
    b.trail = [.typing (judge x q .adequate)] ∧
    c.trail = [.typing (judge x q .adequate),.fill q (evidence .passingWitness) (1/2) (9/10)] ∧
    delivered b = delivered (first x q) ∧ delivered c = delivered (second x q) := by
  let a := fresh x v
  let b : SavedOn V := ⟨{a.mission with
    rows := [{row x with hole := {(row x).hole with typing := .typed q}}]
    wantOf := Function.update a.mission.wantOf "initial" {v}},[.typing (judge x q .adequate)]⟩
  have ask : offer (oneView x v) a (row x) = .typeHole "initial" := if_pos ⟨_,oneEligible x v⟩
  have w : Wins (oneView x v) a (.typeHole "initial") typeG := by
    have h := two (oneView x v) a (.typeHole "initial") (by simp [a,fresh,start,delivered,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row])
      (by simp [a,fresh,start,actions,menu,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row,CanWork,canFill,Available,-one_div]; exact (congrArg (fun z => insert Action.stop ({z} : Finset Action)) ask).trans (Finset.pair_comm _ _)) rfl (.inl rfl)
    simpa [prior,provisional] using h
  have one : click (oneView x v) a (oneProposal x v q) = b :=
    (clickTyping (oneView x v) (s := a) rfl (oneEligible x v) w.1 (fun _ => q) "adequacy-review" .adequate).trans rfl
  have f : Wins (oneView x v) b (.attemptFill "initial") typeG := by
    have h := two (oneView x v) b (.attemptFill "initial") (by simp [b,a,fresh,delivered,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row])
      (by simp [b,a,fresh,actions,menu,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row,CanWork,canFill,Available]; exact Finset.pair_comm _ _) rfl (by simp [b,prior,row])
    simpa [b,prior,row] using h
  have old := run_two x q
  dsimp only
  rw [one,old.2.1,old.2.2.2.2.2.1,click,f.1]
  refine ⟨w,f,rfl,?_,rfl,rfl,?_,?_,?_⟩ <;>
    simp [b,apply,writeFill,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,
      row,state,a,fresh,start,settled,LifecycleFirstFit.facts,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,delivered,update,LifecycleTurn.Examples.instrument] <;> norm_num

theorem resume_run (x : StartInput) (q : String) :
    click (seen x) (resume x (some (first x q))) (.fill q (evidence .passingWitness)) = second x q := rfl

end
end DarkTower.WarMachine.LifecycleClick
