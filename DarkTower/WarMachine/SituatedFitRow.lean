import DarkTower.WarMachine.SituatedHandOver

/-! # Fitting an open row in the situated plan

A fit request uses the row’s saved typing belief, including a refusal.
Item 57 excludes an incomplete typing from the catalogue. A full hand
keeps its old forecast. A partial hand may offer another request.
One entry stands for the fit, typing and eventual fill. No plan adds a later
typing for the same row. The extra move has no charge yet. Writing a pattern
waits outside this trial under 24(d). The hand-over forecast counts offered
fills only when their hole trial G beats stop, including work in later clicks. No move is enacted here.
-/
namespace DarkTower.WarMachine.SituatedFitRow
open DarkTower.AIF DarkTower.AIF.CascadeBuild
open LifecycleClick (Action ViewOn SavedOn actions finish judgments)
open LifecycleFirstFit (Catalogue EligibleIndex)
open SituatedMissionTrial (I eligible wanted)
open SituatedHandOver (attempts rate added)
open SituatedTypingChoice (S O Bits extend preference)
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V)

def requests := (actions c s).biUnion fun a => match a with
  | .fitRow i => {i}
  | _ => ∅

theorem offered (i : String) : i ∈ requests c s ↔ Action.fitRow i ∈ actions c s := by
  constructor
  · intro h
    obtain ⟨a,ha,hi⟩ := Finset.mem_biUnion.mp h
    cases a <;> simp_all
  · exact fun h => Finset.mem_biUnion.mpr ⟨_,h,by simp⟩

/-- The caller supplies the judged catalogue, as in SituatedMissionTrial.
Each offered typing must be represented once, with its accepted note.
The note fixes the cited facts, spans and THEN. The caller still supplies
the predicates, as in LifecycleClick.sameEligibility. -/
def InHand :=
  (∀ i, ∃ r, eligible c fits s i r ∧
    Action.typeHole r.hole.id (LifecycleClick.key (fits.get i).1) ∈ actions c s) ∧
  (∀ id k, Action.typeHole id k ∈ actions c s →
    ∃ i : I fits, (fits.get i).1.rowId = id ∧ LifecycleClick.key (fits.get i).1 = k) ∧
  (∀ i, ∃ q, LifecycleClick.heldFit c s (fits.get i).1.rowId (fits.get i).1 q ∧ LifecycleClick.missing s (fits.get i).1.rowId (fits.get i).1 = ∅) ∧
  Function.Injective (fun i : I fits => ((fits.get i).1.rowId, LifecycleClick.key (fits.get i).1))

theorem separate (hand : InHand c fits s) (i : I fits)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (full : ∀ r, eligible c fits s i r → LifecycleClick.fullInHand c s r) :
    (fits.get i).1.rowId ∉ requests c s := by
  obtain ⟨r,e,named⟩ := hand.1 i
  have openRow : ¬ LifecycleClick.settled s r := by
    rintro (done|held)
    · exact e.fit.2.1 (LifecyclePlanBoundary.creditFilled _ _ done)
    · exact e.fit.2.2.2.2.1 held.2
  have h := LifecycleClick.offers c s r (e.work "") openRow unique
  rw [← e.fit.2.2.1.2.1, offered,h.2.2]
  intro bad
  exact bad.1 (full r e)

abbrev Entry (rs : Finset String) := I fits ⊕ ↥rs
variable (rs : Finset String)

def owner : Entry fits rs → String :=
  Sum.elim (fun i => (fits.get i).1.rowId) Subtype.val
def yields : Entry fits rs → Finset V :=
  Sum.elim (SituatedHandOver.yields fits s) (fun i => s.mission.wantOf i.val)
theorem fullYield (all : ∀ i : I fits, LifecycleClick.missing s (fits.get i).1.rowId (fits.get i).1 = ∅) :
    yields fits s rs = Sum.elim (fun i => (fits.get i).1.square.thenYields)
      (fun i => s.mission.wantOf i.val) := by
  funext i
  cases i with
  | inl i => exact SituatedMissionTrial.full _ _ (all i)
  | inr i => rfl

def allowed (sq : Finset (Entry fits rs)) (_ : Finset Empty) : Prop :=
  (∀ i, Sum.inl i ∈ sq → ∃ r, eligible c fits s i r) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, owner fits rs i = owner fits rs j ∨
    yields fits s rs i = yields fits s rs j → i = j

open SituatedTypingChoice.Forecast (chance adequateValue passing)
open SituatedHandOver (bound)

abbrev requestChance (s : SavedOn V) (i : String) := SituatedHandOver.requestChance s i
abbrev requestBounds (s : SavedOn V) (i : String) := SituatedHandOver.requestBounds s i

theorem freshRequestChance (i : String)
    (noFault : ∀ q o p b ids a, LifecycleClick.EntryOn.fill q o p b ids (some a) ∈ s.trail →
      o.holeId = i → a.typingAfter = none)
    (h : ∀ b omitted said found covered words reviewer, LifecycleClick.EntryOn.typing b omitted said found covered words reviewer ∈ s.trail → b.before.id ≠ i) :
    requestChance s i = added := by
  unfold requestChance SituatedHandOver.requestChance LifecycleClick.typingBelief
  rw [List.findSome?_eq_none_iff.mpr]
  · norm_num [added,bound,LifecycleFirstStep.Defaults.provisional]
  intro a ha
  cases a <;> try rfl
  case typing =>
    rename_i b omitted said found covered words reviewer
    exact if_neg (fun m => h b omitted said found covered words reviewer (List.mem_reverse.mp ha) m.1)
  case fill =>
    rename_i q o p b ids audit
    cases audit with
    | none => rfl
    | some a =>
      dsimp only
      split
      · rename_i ok
        exact noFault _ _ _ _ _ _ (List.mem_reverse.mp ha) ok.1
      · rfl

theorem restartedRequest (i : String) (h : LifecycleClick.typingBelief s i = LifecycleFirstStep.Defaults.provisional.adequacy) :
    requestChance s i = 1/4 := by
  rw [requestChance,SituatedHandOver.requestChance,h]
  norm_num [chance,adequateValue,passing,bound,LifecycleFirstStep.Defaults.provisional]

def chanceOf : Entry fits rs → ℝ :=
  Sum.elim (fun i => requestChance s (fits.get i).1.rowId) (fun i => requestChance s i.val)

theorem chanceBounds (i : Entry fits rs) : 0 ≤ chanceOf fits s rs i ∧ chanceOf fits s rs i ≤ 1 := by
  cases i with
  | inl i => exact requestBounds s (fits.get i).1.rowId
  | inr i => exact requestBounds s i.val

def prediction := SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
  (yields fits s rs) (chanceOf fits s rs) (SituatedHandOver.rateBounds s) (chanceBounds fits s rs)
  (SituatedHandOver.context s (owner fits rs))

theorem freshPrediction
    (noFault : ∀ q o p b ids a, LifecycleClick.EntryOn.fill q o p b ids (some a) ∈ s.trail →
      a.typingAfter = none)
    (named : ∀ i : I fits, ∀ b omitted said found covered words reviewer,
    LifecycleClick.EntryOn.typing b omitted said found covered words reviewer ∈ s.trail → b.before.id ≠ (fits.get i).1.rowId)
    (h : ∀ i ∈ rs, ∀ b omitted said found covered words reviewer,
    LifecycleClick.EntryOn.typing b omitted said found covered words reviewer ∈ s.trail → b.before.id ≠ i) :
    prediction c fits s rs = SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
      (yields fits s rs) (fun _ => added) (SituatedHandOver.rateBounds s)
      (by intro; rw [added,SituatedTypingChoice.Forecast.fresh]; norm_num)
      (SituatedHandOver.context s (owner fits rs)) := by
  have eq : chanceOf fits s rs = fun _ => added := by
    funext i
    cases i with
    | inl i => exact freshRequestChance s _ (fun _ _ _ _ _ _ mem _ => noFault _ _ _ _ _ _ mem) (named i)
    | inr i => exact freshRequestChance s i.val (fun _ _ _ _ _ _ mem _ => noFault _ _ _ _ _ _ mem) (h _ i.property)
  unfold prediction
  generalize chanceBounds fits s rs = hb
  revert hb
  rw [eq]
  intro
  rfl

variable {T : ℕ} (ht : 2 ≤ T)
abbrev ModelTrial (V A : Type) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (T : ℕ) :=
  Trial (S V A Empty) (O V A Empty) (Move A Empty) T

def buildTrial {A : Type} [Fintype A] [DecidableEq A] (q : EndPrediction V A Empty)
    (good : Finset A → Finset Empty → Prop) (horizon : 2 ≤ T) : ModelTrial V A T :=
  let m := extend SituatedMissionTrial.Provisional.reader (finish s)
    SituatedMissionTrial.Provisional.hidden (fun _ => by unfold SituatedMissionTrial.Provisional.hidden; positivity)
    SituatedMissionTrial.Provisional.total
  { gen := ⟨{m with B := situatedBuildKernel q
                    B_nonneg := situatedBuildKernel_nonneg _
                    B_rowsum := situatedBuildKernel_rowsum _},
            preference (wanted s), buildHabit good (Habit.uniform _)⟩
    betaPrior := SituatedMissionTrial.Provisional.temperature
    horizon_pos := lt_of_lt_of_le (by decide : 0 < 2) horizon }

def expanded : ModelTrial V (Entry fits rs) T :=
  buildTrial s (prediction c fits s rs) (allowed c fits s rs) ht

theorem fullTrial (all : ∀ i : I fits, LifecycleClick.missing s (fits.get i).1.rowId (fits.get i).1 = ∅) :
    expanded c fits s rs ht =
    buildTrial s (SituatedHandOver.predict (attempts c s) s.mission.wantOf (rate s)
      (Sum.elim (fun i => (fits.get i).1.square.thenYields) (fun i => s.mission.wantOf i.val))
      (chanceOf fits s rs) (SituatedHandOver.rateBounds s) (chanceBounds fits s rs)
      (SituatedHandOver.context s (owner fits rs)))
      (fun sq _ => (∀ i, Sum.inl i ∈ sq → ∃ r, eligible c fits s i r) ∧
        ∀ i ∈ sq, ∀ j ∈ sq, owner fits rs i = owner fits rs j ∨
          Sum.elim (fun k => (fits.get k).1.square.thenYields) (fun k => s.mission.wantOf k.val) i =
          Sum.elim (fun k => (fits.get k).1.square.thenYields) (fun k => s.mission.wantOf k.val) j → i = j) ht := by
  unfold expanded prediction allowed
  rw [fullYield fits s rs all]

def weights {A : Type} [Fintype A] [DecidableEq A] (t : ModelTrial V A T) := t.gen.E.weight

theorem supported (π : Policy (Move (Entry fits rs) Empty) T) :
    0 < weights (expanded c fits s rs ht) π ↔ Allowable (allowed c fits s rs) π := by
  change 0 < (buildHabit (allowed c fits s rs) (Habit.uniform _) |>.weight π) ↔ _
  by_cases ok : Allowable (allowed c fits s rs) π <;> simp [buildHabit,Habit.uniform,ok]

/-- With no requested fits, retain the original index type and the entire
trial, including the normalization over builds and hidden coordinates. -/
def trialFor : ModelTrial V (I fits) T ⊕ ModelTrial V (Entry fits rs) T :=
  if rs = ∅ then .inl (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)
  else .inr (expanded c fits s rs ht)

def trial (_hand : InHand c fits s) := trialFor c fits s (requests c s) ht

theorem noRequests (hand : InHand c fits s) (h : requests c s = ∅) :
    trial c fits s ht hand = .inl (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht) :=
  if_pos h

theorem withRequests (hand : InHand c fits s) (h : requests c s ≠ ∅) :
    trial c fits s ht hand = .inr (expanded c fits s (requests c s) ht) :=
  if_neg h

section Order
variable (t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
  (same : s.mission.wantOf = t.mission.wantOf) (held : finish s = finish t)
  (trail : s.trail = t.trail)

include perm same held trail in
theorem eligibility (cat : Catalogue V) (i : I cat) (r) :
    eligible c cat s i r ↔ eligible c cat t i r := by
  unfold SituatedMissionTrial.eligible
  have facts : (LifecycleFirstFit.facts s.mission).holds = (LifecycleFirstFit.facts t.mission).holds := held
  constructor <;> intro e <;>
    refine ⟨?_,?_,e.untyped,?_,?_,?_,?_,?_⟩ <;>
    first
    | exact perm.mem_iff.mp e.listed
    | exact perm.mem_iff.mpr e.listed
    | exact fun u hu => e.unique u (perm.mem_iff.mp hu)
    | exact fun u hu => e.unique u (perm.mem_iff.mpr hu)
    | simpa [LifecycleFirstFit.CitedFit, same, facts] using e.fit
    | simpa [LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,perm.mem_iff] using e.work
    | simpa [facts] using e.outstanding
    | simpa [trail] using e.fresh
    | simpa [perm.mem_iff,same] using e.distinct

include perm same held trail in
theorem sameMenu (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r) : actions c s = actions c t := by
  have eq (r) : LifecycleClick.fitsInHand c s r = LifecycleClick.fitsInHand c t r := by
    unfold LifecycleClick.fitsInHand
    have eq (cat : Catalogue V) (i : I cat) (u) :
        EligibleIndex c.text s.mission (judgments s.trail) cat i u =
        EligibleIndex c.text t.mission (judgments t.trail) cat i u :=
      propext (eligibility c s t perm same held trail cat i u)
    simp only [trail,LifecycleClick.refused]
    congr 1
    funext a
    cases a <;> try rfl
    rename_i f v comparison
    cases v <;> try rfl
    apply if_congr
    · apply exists_congr
      intro p
      simp only [← trail]
      rw [eq,trail]
    · simp only [LifecycleClick.mayJudge,LifecycleClick.writtenBy,trail]; rfl
    · rfl
  have facts : (LifecycleFirstFit.facts s.mission).holds = (LifecycleFirstFit.facts t.mission).holds := held
  unfold LifecycleClick.waits LifecycleClick.settled at waiting
  have sameOffer (r) : LifecycleClick.offer c s r = LifecycleClick.offer c t r := by
    simp only [LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.coversKey,eq,trail,LifecycleClick.closed,LifecycleClick.fullInHand,LifecycleClick.owed,held,same]; rfl
  ext a
  simp [actions,LifecycleClick.menu,sameOffer,LifecycleClick.canFill,
    LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,LifecycleClick.settled,
    same,facts,perm.mem_iff]
  grind

include perm same held trail in
theorem order (cost : s.current = t.current) (given : s.mission.stated.holds = t.mission.stated.holds) (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r)
    (first : InHand c fits s) (second : InHand c fits t)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    trial c fits s ht first ≍ trial c fits t ht second := by
  have menu := sameMenu c s t perm same held trail waiting credit
  have ids : requests c s = requests c t := by simp [requests,menu]
  have wants : wanted s = wanted t := by
    ext x
    simp [SituatedMissionTrial.wants,perm.mem_iff,same]
  have elig : eligible c fits s = eligible c fits t :=
    funext fun i => funext fun r => propext (eligibility c s t perm same held trail fits i r)
  have beliefs := SituatedHandOver.permPrior s t perm
    (congrArg (fun x => x.bind (·.chances)) cost) unique
  have rates : rate s = rate t := by funext i; simp only [rate, beliefs]
  have good : SituatedMissionTrial.allowed c fits s = SituatedMissionTrial.allowed c fits t := by
    funext a b
    apply propext
    unfold SituatedMissionTrial.allowed
    change (∀ i ∈ a, ∃ r, eligible c fits s i r) ∧ _ ↔ (∀ i ∈ a, ∃ r, eligible c fits t i r) ∧ _
    simp only [elig,SituatedMissionTrial.credit,LifecycleClick.missing,held,same]
    rfl
  have y : SituatedHandOver.yields fits s = SituatedHandOver.yields fits t := by
    funext i
    simp only [SituatedHandOver.yields,SituatedMissionTrial.credit,LifecycleClick.missing,held,same]
    rfl
  have tab : SituatedHandOver.SameTable s t := ⟨perm,same,given⟩
  have both (r : Finset String) : trialFor c fits s r ht = trialFor c fits t r ht := by
    unfold trialFor
    split
    · simp only [SituatedMissionTrial.trial,SituatedMissionTrial.model,SituatedMissionTrial.Provisional.pref,
        SituatedMissionTrial.Provisional.habit,good,
        SituatedHandOver.forecast,y,SituatedHandOver.requestChance,LifecycleClick.typingOrder s t perm trail,attempts,SituatedHandOver.beats,LifecycleClick.beats,cost,menu,held,wants,rates,beliefs,SituatedHandOver.contextEq tab]
    · have h : allowed c fits s r = allowed c fits t r := by
        funext a b
        apply propext
        unfold allowed
        rw [elig]
        simp only [yields,y,same]
      simp only [expanded,buildTrial,prediction,h,yields,y,chanceOf,requestChance,SituatedHandOver.requestChance,LifecycleClick.typingOrder s t perm trail,attempts,SituatedHandOver.beats,LifecycleClick.beats,cost,menu,held,wants,rates,beliefs,SituatedHandOver.contextEq tab]
      simp only [same]
  unfold trial
  rw [ids,both]
end Order

namespace Example
open LifecycleFirstFit.Example (input text two other alt)
open LifecycleStart (row)
def view : ViewOn (Fin 3) := ⟨text,input.text.contentHash,LifecycleClick.samples [LifecycleClick.key alt]⟩
def noneYet : Catalogue (Fin 3) := []
def fresh := LifecycleClick.fresh input (2 : Fin 3)

theorem freshRequest : requests view fresh = {"initial"} := by
  ext i
  simp [offered,actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.canFill,
    LifecycleClick.needsWrite,LifecycleClick.fitsInHand,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,
    fresh,LifecycleClick.fresh,LifecycleStart.start,row,Finset.subset_iff]

theorem freshFits : InHand view noneYet fresh := by
  refine ⟨fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  intro id k h
  simp [actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,
    LifecycleClick.needsWrite,LifecycleClick.canFill,fresh,LifecycleClick.fresh,LifecycleStart.start,row] at h

abbrev R := requests view fresh
def only : Entry noneYet R := .inr ⟨"initial",by simp [R,freshRequest]⟩
theorem onlyEntry (i : Entry noneYet R) : i = only := by
  rcases i with i|i
  · exact Fin.elim0 i
  · have h := i.property
    change i.val ∈ requests view fresh at h
    rw [freshRequest,Finset.mem_singleton] at h
    exact congrArg Sum.inr (Subtype.ext h)

theorem freshPlans {T : ℕ} (ht : 2 ≤ T) (π : Policy (Move (Entry noneYet R) Empty) T) :
    0 < weights (expanded view noneYet fresh R ht) π ↔
      π = (fun _ => .handOver) ∨ π = (fun j => if j.val = 0 then .addSquare only else .handOver) := by
  rw [supported view noneYet fresh R ht π]
  have ok (sq : Finset (Entry noneYet R)) : allowed view noneYet fresh R sq ∅ :=
    ⟨fun i => Fin.elim0 i,fun i _ j _ _ => (onlyEntry i).trans (onlyEntry j).symm⟩
  have rest (l : List (Move (Entry noneYet R) Empty)) (p : Partial (Entry noneYet R) Empty)
      (h : p.phase ≠ .building ∨ only ∈ p.squares) (tidy : Tidy l p) :
      l = List.replicate l.length .handOver := by
    induction l generalizing p with
    | nil => rfl
    | cons m l ih =>
      obtain ⟨first,next⟩ := tidy
      cases m with
      | addJoining j => exact j.elim
      | addSquare i =>
        rw [onlyEntry i] at first
        exact (h.elim (fun ne => ne first.1) first.2).elim
      | handOver =>
        have after : (step .handOver p).phase ≠ .building := by cases hp : p.phase <;> simp [step,hp]
        rw [ih _ (.inl after) next, List.length_cons,List.replicate_succ,List.length_replicate]
  obtain ⟨n,rfl⟩ : ∃ n, T = n + 2 := ⟨T-2,by omega⟩
  constructor
  · intro h
    have tidy := h.2.1
    rw [List.ofFn_succ,tidy_cons] at tidy
    have whole : List.ofFn π = π 0 :: List.ofFn (fun j => π j.succ) := List.ofFn_succ
    cases e : π 0 with
    | addJoining j => exact j.elim
    | handOver =>
      rw [e] at tidy
      rw [e] at whole
      have tail := rest _ _ (.inl (by simp [step,start])) tidy.2
      left
      apply List.ofFn_injective
      rw [whole,tail,List.ofFn_const]
      simp
      exact (List.replicate_succ ..).symm
    | addSquare i =>
      rw [e,onlyEntry i] at tidy
      rw [e,onlyEntry i] at whole
      have tail := rest _ _ (.inr (by simp [step,start])) tidy.2
      right
      apply List.ofFn_injective
      rw [whole,tail,List.ofFn_succ]
      simp [List.ofFn_const]
      exact List.replicate_succ ..
  · rintro (rfl|rfl)
    · let p := step (.handOver : Move (Entry noneYet R) Empty) start
      have h := run_of_not_building (List.replicate (n+1) .handOver) p (by simp [p,step,start])
      refine ⟨?_,?_,?_⟩
      · rw [HandsOver,stateOf,List.ofFn_succ,List.ofFn_const,run_cons]; exact h.2.2
      · rw [List.ofFn_const]; exact tidy_replicate_handOver _ _
      · rw [built,stateOf,List.ofFn_succ,List.ofFn_const,run_cons]; exact ok _
    · have eq : List.ofFn (fun j : Fin (n+2) => if j.val = 0 then Move.addSquare only
          else .handOver : Fin (n+2) → Move (Entry noneYet R) Empty) =
          .addSquare only :: .handOver :: List.replicate n .handOver := by
        rw [List.ofFn_succ,List.ofFn_succ]; simp [List.ofFn_const]
      have h := run_of_not_building (J := Empty) (List.replicate n .handOver)
        (step .handOver (step (.addSquare only) start)) (by simp [step,start])
      refine ⟨?_,?_,?_⟩
      · rw [HandsOver,stateOf,eq,run_cons,run_cons]; exact h.2.2
      · rw [eq]; exact ⟨⟨rfl,by simp [start]⟩,trivial,tidy_replicate_handOver _ _⟩
      · rw [built,stateOf,eq,run_cons,run_cons,h.1]
        exact ok _

def catalogue : Catalogue (Fin 3) := [(alt,.fits)]
def mixed : SavedOn (Fin 3) :=
  ⟨{two with wantOf := fun i => if i = "initial" then {2} else {1}},
    [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)],[],none⟩

theorem mixedEligible : EligibleIndex text mixed.mission (judgments mixed.trail) (LifecycleClick.single alt)
    (LifecycleClick.only alt) (row input) := by
    have h := LifecycleFirstFit.Example.eligible1
    refine ⟨h.listed,h.unique,h.untyped,⟨h.fit.1,h.fit.2.1,h.fit.2.2.1,rfl,?_,h.fit.2.2.2.2.2⟩,
      h.work,?_,by simp [mixed,judgments,LifecycleFirstFit.openQuestion],?_⟩
    · simp [mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff]
    · simp [mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,
        LifecycleClick.single,LifecycleClick.only,alt,LifecycleFirstFit.Example.pattern]
    · intro t ht _ ne
      rcases List.mem_cons.mp ht with eq|eq
      · exact (ne (congrArg (·.hole.id) eq)).elim
      · rw [List.mem_singleton.mp eq]; decide +kernel
theorem mixedMenu :
    actions view mixed = {.typeHole "initial" (LifecycleClick.key alt),.fitRow "other",.stop} := by
  have named : LifecycleClick.fitsInHand view mixed (row input) = [LifecycleClick.key alt] := by
    unfold LifecycleClick.fitsInHand
    rw [show mixed.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)] from rfl]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_pos]
    · rfl
    exact ⟨alt,rfl,⟨rfl,rfl,by simp [view,LifecycleClick.key]⟩,by simp [LifecycleClick.refused,mixed],mixedEligible⟩
  have otherNone : LifecycleClick.fitsInHand view mixed other = [] := by
    simp [LifecycleClick.fitsInHand,mixed,LifecycleClick.listedPattern,other,row,LifecycleClick.note,
      LifecycleClick.citation,alt,LifecycleFirstFit.Example.pattern]
    grind
  have full : LifecycleClick.fullInHand view mixed (row input) :=
    ⟨_,_,List.mem_singleton_self _,by rw [named]; exact List.mem_singleton_self _,rfl,rfl,⟨rfl,rfl⟩,by
      simp [LifecycleClick.owed,finish,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,
        LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,LifecycleClick.note,alt,LifecycleFirstFit.Example.pattern]⟩
  have one := LifecycleClick.oneKey _ _ _ _ named full
  simp only [actions,LifecycleClick.menu,show mixed.mission.rows = [row input,other] from rfl,
    List.flatMap_cons,List.flatMap_nil,LifecycleClick.offer,one,if_neg (LifecycleClick.noFull _ _ _ otherNone),if_pos full,show LifecycleClick.typingKeys view mixed other = [] by simp [LifecycleClick.typingKeys,otherNone]]
  simp [LifecycleClick.needsWrite,LifecycleClick.canFill,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,mixed,two,
      LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff]
  ext x; simp; tauto

theorem twoEntries :
    requests view mixed = {"other"} ∧
    Action.typeHole "initial" (LifecycleClick.key alt) ∈ actions view mixed :=
  ⟨by simp [requests,mixedMenu],by simp [mixedMenu]⟩

theorem mixedFits : InHand view catalogue mixed := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    exact ⟨row input,mixedEligible,twoEntries.2⟩
  · intro id key h
    simp [mixedMenu] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨0,by decide⟩,rfl,rfl⟩

  · intro i
    fin_cases i
    refine ⟨"Separate jobs",⟨⟨rfl,rfl,by simp [view,LifecycleClick.key,catalogue]⟩,
      by simp [mixed,catalogue,LifecycleClick.note,alt,LifecycleFirstFit.Example.pattern,view,LifecycleClick.samples],by simp [LifecycleClick.refused,mixed,catalogue]⟩,?_⟩
    simp [LifecycleClick.missing,finish,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.ctx0,other,row,catalogue,alt,LifecycleFirstFit.Example.pattern]
  · intro i j _
    fin_cases i; fin_cases j; rfl

/-- V-LEAN-78: the substituted square retains the key and passes the
eligibility check, but promises a different fact from the saved note. -/
def fake := { alt with
  square := { alt.square with thenYields := {0} }
  result := fun _ _ _ _ y => y = {0} }

theorem fakeEligible : EligibleIndex text mixed.mission (judgments mixed.trail)
    (LifecycleClick.single fake) (LifecycleClick.only fake) (row input) := by
  have e := mixedEligible
  refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,
    e.fit.2.2.2.2.1,⟨e.fit.2.2.2.2.2.1,e.fit.2.2.2.2.2.2.1,e.fit.2.2.2.2.2.2.2.1,rfl⟩⟩,
    e.work,?_,e.fresh,?_⟩
  · simp [mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      other,row,Finset.subset_iff,LifecycleClick.single,LifecycleClick.only,fake]
  · intro t ht _ ne
    rcases List.mem_cons.mp ht with eq|eq
    · exact (ne (congrArg (·.hole.id) eq)).elim
    · rw [List.mem_singleton.mp eq]; decide +kernel

theorem substituted : ¬ InHand view (LifecycleClick.single fake) mixed := by
  intro hand
  obtain ⟨q,⟨_,⟨j,d,comparison,mem,_⟩,_⟩,_⟩ := hand.2.2.1 (LifecycleClick.only fake)
  have eq := (LifecycleClick.EntryOn.fitted.inj (List.mem_singleton.mp mem)).1
  have yields := congrArg LifecycleClick.FitNote.thenFacts eq
  exact (by decide : ({0} : Finset (Fin 3)) ≠ {2}) yields

theorem doubled : ¬ InHand view (catalogue ++ catalogue) mixed := by
  intro hand
  have eq := hand.2.2.2 (a₁ := ⟨0,by decide⟩) (a₂ := ⟨1,by decide⟩) rfl
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val eq)

theorem noFills : attempts view fresh = ∅ ∧ attempts view mixed = ∅ := by
  constructor <;> ext i <;> rw [SituatedHandOver.offered]
  · simp [actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.canFill,
      fresh,LifecycleClick.fresh,LifecycleStart.start,row,LifecycleClick.fitsInHand,LifecycleClick.needsWrite]
  · simp [mixedMenu]

end Example
end
end DarkTower.WarMachine.SituatedFitRow
