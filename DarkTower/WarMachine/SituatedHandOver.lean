import DarkTower.WarMachine.SituatedMissionTrial

/-!
# Hand-over in a situated mission

This completes `Forecast.forecast` and the parameter `Q` of
`SituatedMissionTrial.trial`. The forecast covers fills in this click's
later moves and in later clicks, not in one attempt. Nothing yet charges
the plan for the moves this takes. An added square's chance averages over
the judge's verdict instead of waiting for it. Independence is provisional.

Item 78(a) models passes as independent given that needs are done.
A common cause of two passes is counted twice. The saved credit rule
checks all the passes together and can release an earlier fill.

An offered fill counts only if its hole trial G is strictly below stop's.
The filter uses the hole level's own comparison and follows any change to
its preference or instrument. An omitted row stays open for entry 6.
The click's menu supplies eligibility, including any waiting condition.
The forecast also gives a value to builds with two squares for one row.
The plan forbids them, so no policy with weight reads that value.
Item 57 credits an incomplete named typing with no facts.
-/
namespace DarkTower.WarMachine.SituatedHandOver
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyRollout PolicyHorizon
open LifecycleClick (Action ViewOn SavedOn actions prior direct)
open LifecycleFirstStep (obs stopG typeG)
open LifecycleTurnEFE (attemptPolicy returnPolicy)
open LifecycleFirstStep.Defaults (provisional)
open SituatedTypingChoice.Forecast (mix pass passing chance fresh)
open scoped Classical
noncomputable section

section Products
variable {K V : Type} [DecidableEq K] [DecidableEq V]
  (y : K → Finset V) (q : K → ℝ) (d : Finset K) (s z : Finset V)
def weight (u : Finset K) := (∏ i ∈ u, q i) * ∏ i ∈ d \ u, (1 - q i)
def mass := ∑ u ∈ d.powerset, if z = s ∪ u.biUnion y then weight q d u else 0
theorem total : ∑ u ∈ d.powerset, weight q d u = 1 := by
  simp [weight,← Finset.prod_add]
theorem nonnegative (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (u : Finset K) : 0 ≤ weight q d u :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (h i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h i).2)
theorem one (i : K) : mass y q {i} s z = mix (q i) s (y i) z := by
  rw [mass,show ({i} : Finset K) = insert i ∅ by simp,Finset.sum_powerset_insert (show i ∉ (∅ : Finset K) by simp)]
  simp [weight,mix]
theorem pairMass (i j : K) (ne : i ≠ j) : mass y q {i,j} s z =
    (if z = s then (1-q i)*(1-q j) else 0) +
    (if z = s ∪ y i then q i*(1-q j) else 0) +
    (if z = s ∪ y j then (1-q i)*q j else 0) +
    (if z = s ∪ (y i ∪ y j) then q i*q j else 0) := by
  rw [mass,show ({j} : Finset K) = insert j ∅ by simp,Finset.sum_powerset_insert (show i ∉ insert j ∅ by simp [ne]),
    Finset.sum_powerset_insert (show j ∉ (∅ : Finset K) by simp),
    Finset.sum_powerset_insert (show j ∉ (∅ : Finset K) by simp)]
  have e : ({j} : Finset K) \ {i} = {j} := by ext; simp; grind
  have f : ({j} : Finset K) \ {i,j} = ∅ := by ext; simp; grind
  simp [weight,ne,e,f]
  ac_rfl
private theorem marginal (i : K) (hi : i ∈ d) :
    (∑ u ∈ d.powerset, if i ∈ u then weight q d u else 0) = q i := by
  rw [← Finset.insert_erase hi,Finset.sum_powerset_insert (Finset.notMem_erase i d)]
  have out (u : Finset K) (hu : u ∈ (d.erase i).powerset) : i ∉ u :=
    fun m => Finset.notMem_erase i d (Finset.mem_powerset.mp hu m)
  rw [Finset.sum_eq_zero (fun u hu => if_neg (out u hu)),zero_add]
  calc
    _ = ∑ u ∈ (d.erase i).powerset, q i * weight q (d.erase i) u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [if_pos (Finset.mem_insert_self _ _),weight,weight,Finset.prod_insert (out u hu)]
      have eq : insert i (d.erase i) \ insert i u = d.erase i \ u := by ext; simp; tauto
      rw [eq,mul_assoc]
    _ = _ := by rw [← Finset.mul_sum,total,mul_one]
theorem cover [Fintype V] (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (i : K) (hi : i ∈ d) :
    let p := ∑ z ∈ Finset.univ.filter (fun z => y i ⊆ z), mass y q d s z
    q i ≤ p ∧ (¬ y i ⊆ s ∪ (d.erase i).biUnion y → q i = p) := by
  dsimp only
  rw [← marginal q d i hi]
  unfold mass
  rw [Finset.sum_comm]
  have yes (u : Finset K) (hit : i ∈ u) : y i ⊆ s ∪ u.biUnion y :=
    fun v hv => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hit,hv⟩)
  constructor
  · refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hit : i ∈ u
    · rw [if_pos hit,if_pos (yes u hit)]
    · rw [if_neg hit]
      split <;> first | exact nonnegative q d h u | exact le_rfl
  · intro missing
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hit : i ∈ u
    · rw [if_pos hit,if_pos (yes u hit)]
    · have sub : u ⊆ d.erase i :=
        fun j hj => Finset.mem_erase.mpr ⟨fun e => hit (e ▸ hj),Finset.mem_powerset.mp hu hj⟩
      rw [if_neg hit,if_neg (fun e => missing (e.trans
        (Finset.union_subset_union (Finset.Subset.refl _) (Finset.biUnion_subset_biUnion_of_subset_left y sub))))]
end Products

variable {V A : Type} [Fintype V] [DecidableEq V] [DecidableEq A]
/-- Draw the same passes as mass, then compute the endpoint once. -/
def massBy {K : Type} [DecidableEq K] (q : K → ℝ) (d : Finset K)
    (out : Finset K → Finset V) (z : Finset V) :=
  ∑ u ∈ d.powerset, if z = out u then weight q d u else 0

theorem massByTotal {K : Type} [DecidableEq K] (q : K → ℝ) (d : Finset K)
    (out : Finset K → Finset V) : ∑ z, massBy q d out z = 1 := by
  unfold massBy
  rw [Finset.sum_comm]
  simp [total]

omit [Fintype V] in
theorem massByPositive {K : Type} [DecidableEq K] (q : K → ℝ) (d : Finset K)
    (out : Finset K → Finset V) (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (z : Finset V) :
    0 ≤ massBy q d out z := by
  refine Finset.sum_nonneg fun u _ => ?_
  split
  · exact nonnegative q d h u
  · exact le_rfl

omit [Fintype V] in
theorem massByPreserves {K : Type} [DecidableEq K] (q : K → ℝ) (d : Finset K)
    (out : Finset K → Finset V) (x z : Finset V) (h : ∀ u, x ⊆ out u)
    (pos : 0 < massBy q d out z) : x ⊆ z := by
  by_contra no
  apply lt_irrefl (0:ℝ)
  apply pos.trans_le
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro u _
  exact if_neg (fun eq => no ((h u).trans (Finset.Subset.refl _ |>.trans (le_of_eq eq.symm))))

open LifecycleHoleRows (Row)
open LifecycleClick (finish)
open LifecycleHoleContext (fill)

/-- A success on an existing row makes the same fill as work on that row.
An added typing forecasts the later fill of its named row. Only the goal
of a successful typing changes. A filled row already in the table stays. -/
def mark (r : Row) (hit : Finset String) (extra : String → Option (Finset V)) :=
  if (extra r.hole.id).isSome then
    {r with hole := {r.hole with typing := .filled (r.hole.fillClaim.getD "")}}
  else if r.hole.id ∈ hit then fill r else r

def written (s : SavedOn V) (hit : Finset String) (extra : String → Option (Finset V)) : SavedOn V :=
  {s with mission := {s.mission with
    rows := s.mission.rows.map fun r => mark r hit extra
    wantOf := fun i => (extra i).getD (s.mission.wantOf i)}}

def result (s t : SavedOn V) (hit : Finset String) (extra : String → Option (Finset V)) (x : Finset V) :=
  x ∪ (finish (written t hit extra) \ finish s)

/-- The independent case includes a need secured by an existing, self-contained
fill. Such a source remains present when a different row is worked. -/
def free (s : SavedOn V) := ∀ r ∈ s.mission.rows, ∀ i ∈ r.needs.getD [],
  ∃ t ∈ s.mission.rows, t.hole.id = i ∧ LifecycleHoleContext.Filled t ∧ t.needs.getD [] = []

theorem noNeeds (s : SavedOn V) (h : ∀ r ∈ s.mission.rows, r.needs.getD [] = []) : free s := by
  intro r hr
  simp [h r hr]

/-- Only the rows, goal function and stated facts enter the credit check. -/
def SameTable (s t : SavedOn V) :=
  s.mission.rows.Perm t.mission.rows ∧ s.mission.wantOf = t.mission.wantOf ∧
  s.mission.stated.holds = t.mission.stated.holds

theorem SameTable.facts {s t : SavedOn V} (h : SameTable s t) : finish s = finish t := by
  ext v
  rw [finish,finish,LifecycleFirstFit.factsHeld,LifecycleFirstFit.factsHeld]
  simp only [h.1.mem_iff,h.2.1,h.2.2,LifecyclePlanBoundary.creditPerm _ _ h.1 h.2.1 h.2.2]

theorem SameTable.writes {s t : SavedOn V} (h : SameTable s t) (u : Finset String)
    (e : String → Option (Finset V)) : SameTable (written s u e) (written t u e) :=
  ⟨h.1.map _,by simp [written,h.2.1],h.2.2⟩

theorem SameTable.resultEq {s t s' t' : SavedOn V} (h : SameTable s t) (h' : SameTable s' t')
    (u : Finset String) (e : String → Option (Finset V)) (x : Finset V) :
    result s s' u e x = result t t' u e x := by
  rw [result,result,h.facts,(h'.writes u e).facts]

theorem SameTable.freeEq {s t : SavedOn V} (h : SameTable s t) : free s ↔ free t := by
  simp only [free,h.1.mem_iff]

theorem idleResult (s : SavedOn V) (x : Finset V) :
    result s s ∅ (fun _ => none) x = x := by
  have eq : written s ∅ (fun _ => none) = s := by
    rcases s with ⟨⟨entry,rows,st,goals⟩,trail,splits⟩
    simp [written,mark]
  simp [result,eq]

/-- A list of actual fill writes, with the pass set read from the resulting
typing. The belief and the breadcrumb fields are irrelevant to credit. -/
def writes (s : SavedOn V) (xs : List (Row × LifecycleClick.EntryOn V)) :=
  xs.foldl (fun t w => LifecycleClick.writeFill t w.1 w.2) s

def writesRow (xs : List (Row × LifecycleClick.EntryOn V)) (r : Row) :=
  xs.foldl (fun t w => if t.hole.id = w.1.hole.id then w.1 else t) r

theorem writesFields (s : SavedOn V) (xs : List (Row × LifecycleClick.EntryOn V)) :
    (writes s xs).mission.rows = s.mission.rows.map (writesRow xs) ∧
    (writes s xs).mission.wantOf = s.mission.wantOf ∧
    (writes s xs).mission.stated = s.mission.stated := by
  induction xs generalizing s with
  | nil => simp [writes,show writesRow ([] : List (Row × LifecycleClick.EntryOn V)) = id from rfl]
  | cons w xs ih =>
    rw [show writes s (w::xs) = writes (LifecycleClick.writeFill s w.1 w.2) xs from rfl]
    obtain ⟨rows,goals,stated⟩ := ih (LifecycleClick.writeFill s w.1 w.2)
    exact ⟨by rw [rows]; simp [LifecycleClick.writeFill,List.map_map,writesRow,Function.comp_def],goals,stated⟩

theorem agreesWrite (s : SavedOn V) (u : Finset String) (xs : List (Row × LifecycleClick.EntryOn V))
    (h : ∀ r ∈ s.mission.rows, writesRow xs r =
      {mark (V := V) r u (fun _ => none) with belief := (writesRow xs r).belief}) :
    finish (writes s xs) = finish (written s u (fun _ => none)) := by
  let t := written s u (fun _ => none)
  let f := fun r : Row => {r with belief := (writesRow xs r).belief}
  have fields := writesFields s xs
  have id (r : Row) : (mark (V := V) r u (fun _ => none)).hole.id = r.hole.id := by
    simp [mark]; split; · unfold fill; split <;> rfl
    · rfl
  have belief (r r' : Row) (eq : r.hole.id = r'.hole.id) : (writesRow xs r).belief = (writesRow xs r').belief ∨
      writesRow xs r = r ∧ writesRow xs r' = r' := by
    clear h fields
    induction xs generalizing r r' with
    | nil => exact .inr ⟨rfl,rfl⟩
    | cons w xs ih =>
      simp only [writesRow,List.foldl_cons,eq]
      split
      · exact .inl rfl
      · exact ih r r' eq
  have rows : (writes s xs).mission.rows = t.mission.rows.map f := by
    rw [fields.1,show t.mission.rows = s.mission.rows.map (fun r => mark (V := V) r u (fun _ => none)) from rfl,List.map_map]
    apply List.map_congr_left
    intro r hr
    have good := h r hr
    have same := belief (mark (V := V) r u (fun _ => none)) r (id r)
    have bel : (writesRow xs (mark (V := V) r u (fun _ => none))).belief = (writesRow xs r).belief := by
      rcases same with a|⟨a,b⟩
      · exact a
      rw [a,b]
      simp [mark]; split; · unfold fill; split <;> rfl
      · rfl
    simp only [Function.comp_def,f,bel]
    exact good
  have credit := LifecycleClick.creditMap t (writes s xs) f rows fields.2.1 fields.2.2
    (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  ext a
  rw [finish,finish,LifecycleFirstFit.factsHeld,LifecycleFirstFit.factsHeld,rows,fields.2.1,fields.2.2]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,hr,c,hv⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    exact ⟨b,hb,(credit b).mp c,hv⟩
  · rintro ⟨r,hr,c,hv⟩
    exact ⟨f r,List.mem_map_of_mem hr,(credit r).mpr c,hv⟩

theorem heldAfter (s : SavedOn V) (u : Finset String) :
    finish s ⊆ finish (written s u (fun _ => none)) := by
  let t := written s u (fun _ => none)
  let f := fun r : Row => mark (V := V) r u (fun _ => none)
  have same (r : Row) : (f r).hole.id = r.hole.id ∧ (f r).needs = r.needs ∧
      (LifecycleHoleContext.Filled r → LifecycleHoleContext.Filled (f r)) := by
    simp [f,mark]
    split
    · unfold fill
      split
      · simp [LifecycleHoleContext.Filled]; grind
      · simp
    · simp
  have move (r : Row) (h : LifecyclePlanBoundary.credited s.mission r) :
      LifecyclePlanBoundary.credited t.mission (f r) := by
    apply h (fun a => LifecyclePlanBoundary.credited t.mission (f a))
    intro a done needs
    apply LifecyclePlanBoundary.creditRule _ _ ((same a).2.2 done)
    intro i hi
    rw [(same a).2.1] at hi
    obtain ⟨b,hb,id,q⟩ := needs i hi
    refine ⟨f b,List.mem_map_of_mem hb,(same b).1.trans id,?_⟩
    rcases q with hit | ⟨ne,all⟩
    · exact .inl hit
    · refine .inr ⟨ne,fun v hv => ?_⟩
      rcases all v hv with old | ⟨j,hj,c,a⟩
      · exact .inl old
      · exact .inr ⟨f j,List.mem_map_of_mem hj,c,by rw [(same j).1];exact a⟩
  intro v hv
  apply LifecycleFirstFit.factsHeld.mpr
  rcases LifecycleFirstFit.factsHeld.mp hv with old | ⟨r,hr,c,a⟩
  · exact .inl old
  · exact .inr ⟨f r,List.mem_map_of_mem hr,move _ c,by rw [(same r).1];exact a⟩

theorem passes (s : SavedOn V) (u : Finset String) (xs : List (Row × LifecycleClick.EntryOn V))
    (h : ∀ r ∈ s.mission.rows, writesRow xs r =
      {mark (V := V) r u (fun _ => none) with belief := (writesRow xs r).belief}) :
    result s s u (fun _ => none) (finish s) = finish (writes s xs) := by
  rw [agreesWrite _ _ _ h,result]
  exact Finset.union_sdiff_of_subset (heldAfter s u)

def units (rows : Finset String) (p : Partial A Empty) : Finset (String ⊕ A) :=
  rows.image Sum.inl ∪ p.squares.image Sum.inr
/-- For a successful future typing, use its owner's offered yield. A
failed typing adds nothing. The caller supplies the same owner map as
the plan's one-entry-per-row check. -/
def endpoint (s : SavedOn V) (owner : A → String) (y : A → Finset V)
    (x : Finset V) (u : Finset (String ⊕ A)) :=
  let slots := u.biUnion (Sum.elim (fun _ => ∅) (fun i => {i}))
  result s s (u.biUnion (Sum.elim (fun i => {i}) (fun _ => ∅)))
    (fun i => (slots.toList.find? fun j => owner j == i).map y) x

theorem emptyEndpoint (s : SavedOn V) (owner : A → String) (y : A → Finset V) (x : Finset V) :
    endpoint s owner y x ∅ = x := by simp [endpoint,idleResult]

def predict (rows : Finset String) (goal : String → Finset V) (rate : String → ℝ)
    (y : A → Finset V) (q : A → ℝ) (hr : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (table : Option (SavedOn V × (A → String)) := none) : EndPrediction V A Empty where
  mass p s z := if p.phase = .justHanded then
    match table with
    | none => mass (Sum.elim goal y) (Sum.elim rate q) (units rows p) s z
    | some (t,owner) => massBy (Sum.elim rate q) (units rows p) (endpoint t owner y s) z
    else if z = s then 1 else 0
  nonneg p s z := by
    split
    · have h : ∀ i, 0 ≤ Sum.elim rate q i ∧ Sum.elim rate q i ≤ 1 := by
        rintro (i|i); exact hr i; exact hq i
      cases table with
      | none => exact massByPositive _ _ (fun u => s ∪ u.biUnion (Sum.elim goal y)) h z
      | some t => exact massByPositive _ _ _ h z
    · split <;> norm_num
  rowsum p s := by
    by_cases h : p.phase = .justHanded
    · simp only [if_pos h]
      cases table with
      | none => exact massByTotal _ _ (fun u => s ∪ u.biUnion (Sum.elim goal y))
      | some t => exact massByTotal _ _ _
    · simp [h]

def context (s : SavedOn V) (owner : A → String) :=
  if free s then none else some (s,owner)

omit [DecidableEq A] in
theorem contextFree (s : SavedOn V) (owner : A → String) (h : free s) :
    context s owner = none := if_pos h

theorem contextEq {s t : SavedOn V} (h : SameTable s t) (owner : A → String)
    (y : A → Finset V) (q : A → ℝ) (rows : Finset String) (r : String → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    predict rows s.mission.wantOf r y q hr hq (context s owner) =
    predict rows t.mission.wantOf r y q hr hq (context t owner) := by
  unfold predict
  congr 1
  funext p x z
  simp only [context,h.freeEq,h.2.1]
  split
  · by_cases hf : free t
    · simp [hf]
    · have eq : endpoint s owner y x = endpoint t owner y x := by
        funext u
        exact h.resultEq h _ _ _
      simp [hf,eq]
  · rfl

section Pair
variable (rows : Finset String) (goal : String → Finset V) (rate : String → ℝ)
    (y : A → Finset V) (q : A → ℝ) (hr : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
variable (p : Partial A Empty) (x z : Finset V)
theorem pair (h : p.phase = .justHanded) (none : rows = ∅)
    (i j : A) (sq : p.squares = {i,j}) (ne : i ≠ j) :
    (predict rows goal rate y q hr hq).mass p x z =
    (if z = x then (1-q i)*(1-q j) else 0) +
    (if z = x ∪ y i then q i*(1-q j) else 0) +
    (if z = x ∪ y j then (1-q i)*q j else 0) +
    (if z = x ∪ (y i ∪ y j) then q i*q j else 0) := by
  simp only [predict,if_pos h,units,none,sq,Finset.image_empty,Finset.empty_union,
    Finset.image_insert,Finset.image_singleton,pairMass _ _ _ _ (Sum.inr i) (Sum.inr j) (by simp [ne]),Sum.elim_inr]

end Pair
variable (c : ViewOn V) (fits : LifecycleFirstFit.Catalogue V) (s : SavedOn V)
abbrev beats (s : SavedOn V) (i : String) := LifecycleClick.beats s i

def attempts := ((actions c s).biUnion fun a => match a with
  | .attemptFill i => {i}
  | _ => ∅).filter (beats s)

theorem offered (i : String) :
    i ∈ attempts c s ↔ Action.attemptFill i ∈ actions c s ∧ beats s i := by
  rw [attempts, Finset.mem_filter]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨a,ha,hi⟩ := Finset.mem_biUnion.mp h
    cases a <;> simp_all
  · exact fun h => Finset.mem_biUnion.mpr ⟨_,h,by simp⟩

theorem comparison (i : String) (h : Action.attemptFill i ∈ actions c s) :
    beats s i ↔ LifecycleClick.holeScore s (actions c s) ⟨_,h⟩ < LifecycleClick.holeScore s (actions c s) (LifecycleClick.idle c s) :=
  LifecycleClick.holeComparison s i _ _ _ rfl rfl

theorem best_not_stop (old : s.current = none) (h : (attempts c s).Nonempty) : (LifecycleClick.best c s).val ≠ .stop := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨mem,win⟩ := (offered c s i).mp hi
  intro eq
  have same : LifecycleClick.best c s = LifecycleClick.idle c s := Subtype.ext eq
  have least : LifecycleClick.G c s (LifecycleClick.best c s) ≤ LifecycleClick.G c s ⟨_,mem⟩ :=
    (LifecycleClick.minimum c s).choose_spec _
  rw [same] at least
  rw [LifecycleClick.directG,LifecycleClick.directG] at least
  rw [beats,LifecycleClick.beats,old] at win
  exact (not_lt_of_ge least) win

theorem stopScore : (direct (prior s .stop)).expectedFreeEnergy obs returnPolicy 0 = ↑stopG := by
  rw [show prior s .stop = 1/2 from rfl, LifecycleClick.half,
    ← (LifecycleFirstStep.scores LifecycleStart.Example.single).2, LifecycleFirstStep.projection]
  rfl

theorem retryOut (old : s.current = none) (i : String) (h : prior s (.attemptFill i) = 1/10) : i ∉ attempts c s := by
  rw [offered, beats, LifecycleClick.beats, old,h]
  exact fun a => LifecycleClick.losesRetry a.2

theorem halfIn (i : String) (h : Action.attemptFill i ∈ actions c s)
    (b : prior s (.attemptFill i) = 1/2)
    (base : (s.current.getD LifecyclePreferenceTable.startReadout).learned = none) : i ∈ attempts c s := by
  rw [offered, beats, LifecycleClick.beats, b]
  exact ⟨h, LifecycleClick.liveHalf _ base⟩

theorem excluded (r : LifecycleHoleRows.Row) (listed : r ∈ s.mission.rows)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (h : LifecycleClick.settled s r ∨ r.hole.resolver = .operator) :
    r.hole.id ∉ attempts c s := by
  rw [offered]
  intro hit
  have bad := hit.1
  rcases h with done|reserved
  · exact (LifecycleClick.noWork c s r listed unique done).2.1 bad
  have key (t : LifecycleHoleRows.Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :=
    List.inj_on_of_nodup_map unique ht listed eq
  simp [actions,LifecycleClick.menu,LifecycleClick.canFill] at bad
  grind
def bound (b : ℚ) := max 0 (min 1 b)
theorem directBelief (b : ℚ) :
    (direct b).gen.model.q₀ (.holds,.notProbed) = (bound b : ℝ) := rfl
def rate (i : String) := pass (bound (prior s (.attemptFill i)))
theorem rateBounds (i : String) : 0 ≤ rate s i ∧ rate s i ≤ 1 := by
  have a : 0 ≤ (bound (prior s (.attemptFill i)) : ℝ) := by
    exact_mod_cast le_max_left (0:ℚ) (min 1 (prior s (.attemptFill i)))
  have b : (bound (prior s (.attemptFill i)) : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 (prior s (.attemptFill i)))
  unfold rate
  rw [passing]
  constructor <;> linarith
open SituatedTypingChoice.Forecast (adequateValue)
/-- The fit is forecast as one answer on this row, using its saved typing belief. -/
def requestChance (s : SavedOn V) (i : String) := chance 1 (bound (LifecycleClick.typingBelief s i)) (1/2)

theorem requestBounds (s : SavedOn V) (i : String) : 0 ≤ requestChance s i ∧ requestChance s i ≤ 1 := by
  let b := LifecycleClick.typingBelief s i
  have lo : (0:ℝ) ≤ bound b := by exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have hi : (bound b : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  rw [requestChance,chance,adequateValue,passing]
  norm_num
  dsimp [b] at lo hi
  constructor <;> linarith

def added := chance 1 provisional.adequacy (1/2)
def yields (i : SituatedMissionTrial.I fits) := SituatedMissionTrial.credit s (fits.get i).1
def forecast := predict (attempts c s) s.mission.wantOf (rate s) (yields fits s)
  (fun i => requestChance s (fits.get i).1.rowId) (rateBounds s) (fun _ => requestBounds s _)
  (context s (fun i => (fits.get i).1.rowId))

variable (p : Partial (SituatedMissionTrial.I fits) Empty) (x z : Finset V)
theorem unchanged (h : p.phase ≠ .justHanded ∨ attempts c s = ∅ ∧ p.squares = ∅) :
    (forecast c fits s).mass p x z = if z = x then 1 else 0 := by
  rcases h with h|⟨a,b⟩
  · simp [forecast,predict,h]
  · simp [forecast,predict,a,b,units,context]; split <;> simp [mass,massBy,weight,emptyEndpoint]
theorem failed (old : s.current = none) (h : ∀ i, Action.attemptFill i ∈ actions c s →
    prior s (.attemptFill i) = 1/10) (none : p.squares = ∅) :
    (forecast c fits s).mass p x z = if z = x then 1 else 0 := by
  apply unchanged c fits s p x z
  exact .inr ⟨Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    retryOut c s old i (h i ((offered c s i).mp hi).1) hi, none⟩

theorem single (h : p.phase = .justHanded) (none : attempts c s = ∅)
    (i : SituatedMissionTrial.I fits) (oneSquare : p.squares = {i}) (freeRows : free s) :
    (forecast c fits s).mass p x z = mix (requestChance s (fits.get i).1.rowId) x (yields fits s i) z := by
  simp only [forecast,predict,contextFree _ _ freeRows,if_pos h,units,none,oneSquare,Finset.image_empty,
    Finset.image_singleton,Finset.empty_union,one,Sum.elim_inr]
theorem typed (h : p.phase = .justHanded) (none : p.squares = ∅)
    (i : String) (oneRow : attempts c s = {i}) (freeRows : free s) :
    (forecast c fits s).mass p x z = mix (rate s i) x (s.mission.wantOf i) z := by
  simp only [forecast,predict,contextFree _ _ freeRows,if_pos h,units,none,oneRow,Finset.image_empty,
    Finset.image_singleton,Finset.union_empty,one,Sum.elim_inl]
/-- The marginal is now the weight of the draws that credit the goal.
An attempted row can fail to count even when its own pass is present. -/
theorem rowCover (h : p.phase = .justHanded) (i : String) :
    let goal := s.mission.wantOf i
    let d := units (attempts c s) p
    let y := yields fits s
    let q := Sum.elim (rate s) (fun j => requestChance s (fits.get j).1.rowId)
    let out := if free s then fun u => x ∪ u.biUnion (Sum.elim s.mission.wantOf y)
      else endpoint s (fun j => (fits.get j).1.rowId) y x
    ∑ z ∈ Finset.univ.filter (fun z => goal ⊆ z), (forecast c fits s).mass p x z =
      ∑ u ∈ d.powerset, if goal ⊆ out u then weight q d u else 0 := by
  dsimp only
  simp only [forecast,predict,if_pos h,context]
  by_cases hf : free s <;> simp [hf,mass,massBy] <;> rw [Finset.sum_comm] <;> simp

theorem freeCover (h : p.phase = .justHanded) (i : String) (hi : i ∈ attempts c s) (freeRows : free s) :
    let goal := s.mission.wantOf i
    let chance := ∑ z ∈ Finset.univ.filter (fun z => goal ⊆ z), (forecast c fits s).mass p x z
    rate s i ≤ chance ∧ (¬ goal ⊆ x ∪ ((units (attempts c s) p).erase (.inl i)).biUnion
      (Sum.elim s.mission.wantOf (yields fits s)) → rate s i = chance) := by
  simp only [forecast,predict,contextFree _ _ freeRows,if_pos h]
  have prob (j : String ⊕ SituatedMissionTrial.I fits) :
      0 ≤ Sum.elim (rate s) (fun i => requestChance s (fits.get i).1.rowId) j ∧ Sum.elim (rate s) (fun i => requestChance s (fits.get i).1.rowId) j ≤ 1 := by
    cases j with
    | inl j => exact rateBounds s j
    | inr j => exact requestBounds s _
  exact cover (Sum.elim s.mission.wantOf (yields fits s)) _ (units (attempts c s) p) x prob
    (Sum.inl i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
theorem different (t : SavedOn V) (i : String) (h : p.phase = .justHanded)
    (none : p.squares = ∅) (a : attempts c s = {i}) (b : attempts c t = {i})
    (same : s.mission.wantOf i = t.mission.wantOf i) (missing : ¬ s.mission.wantOf i ⊆ x)
    (diff : bound (prior s (.attemptFill i)) ≠ bound (prior t (.attemptFill i)))
    (freeS : free s) (freeT : free t) :
    (forecast c fits s).mass p x x ≠ (forecast c fits t).mass p x x := by
  rw [typed c fits s p x x h none i a freeS,typed c fits t p x x h none i b freeT,← same]
  have ne : x ≠ x ∪ s.mission.wantOf i :=
    fun e => missing (e.symm ▸ Finset.subset_union_right)
  simp [mix,ne,rate,passing,diff]
theorem permStoredPrior (t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    LifecycleClick.storedPrior s = LifecycleClick.storedPrior t := by
  funext i
  let f := fun (r : LifecycleHoleRows.Row) => r.hole.id == i
  have find : s.mission.rows.find? f = t.mission.rows.find? f := by
    cases a : s.mission.rows.find? f <;> cases b : t.mission.rows.find? f
    · rfl
    · exact absurd (List.find?_some b)
        (List.find?_eq_none.mp a _ (perm.mem_iff.mpr (List.mem_of_find?_eq_some b)))
    · exact absurd (List.find?_some a)
        (List.find?_eq_none.mp b _ (perm.mem_iff.mp (List.mem_of_find?_eq_some a)))
    · apply congrArg some
      apply List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some a)
        (perm.mem_iff.mpr (List.mem_of_find?_eq_some b))
      have ha := beq_iff_eq.mp (List.find?_some (p := f) a)
      have hb := beq_iff_eq.mp (List.find?_some (p := f) b)
      exact ha.trans hb.symm
  simp only [LifecycleClick.storedPrior,show (fun r : LifecycleHoleRows.Row => r.hole.id == i) = f from rfl,find]

theorem permPrior (t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
    (reading : LifecycleClick.chanceReading s = LifecycleClick.chanceReading t)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) : prior s = prior t := by
  have stored := permStoredPrior s t perm unique
  funext a
  cases a <;> simp only [prior,reading,stored]


theorem order (t : SavedOn V) (cost : s.current = t.current) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : LifecycleClick.finish s = LifecycleClick.finish t)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (given : s.mission.stated.holds = t.mission.stated.holds)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r) :
    (forecast c fits s).mass p x z = (forecast c fits t).mass p x z := by
  have beliefs := permPrior s t perm (congrArg (fun x => x.bind (·.chances)) cost) unique
  unfold LifecycleClick.waits LifecycleClick.settled at waiting
  have ids : attempts c s = attempts c t := by
    ext i
    rw [offered,offered,beats,beats,LifecycleClick.beats,LifecycleClick.beats,beliefs,cost]
    simp [actions,LifecycleClick.menu,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.settled,same,perm.mem_iff]
    change (LifecycleFirstFit.facts s.mission).holds = (LifecycleFirstFit.facts t.mission).holds at held
    rw [held]
    grind
  have rates : rate s = rate t := by funext i; simp only [rate, beliefs]
  have eq : yields fits s = yields fits t := by
    funext i
    simp only [yields,SituatedMissionTrial.credit,LifecycleClick.missing,same,held]
    rfl
  have tab : SameTable s t := ⟨perm,same,given⟩
  simp only [forecast,ids,rates,eq,requestChance,LifecycleClick.typingOrder s t perm trail,contextEq tab]

namespace Example
open SituatedMissionTrial.Example (view saved)
open LifecycleTurn LifecycleTurnModel LifecycleTurnEFE
open SituatedTypingChoice.Forecast (cat Id P Q trial3)
open LifecycleFirstFit.Example (two other mission ctx0 input alt text)
open LifecycleHoleContext (held Filled)
open LifecycleStart (row)
theorem noTyped : attempts view saved = ∅ := by
  ext i
  simp [offered,actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.canFill,
    saved,two,other,row]
  grind
theorem freeSaved : free saved := by simp [free,saved,two,other,row]

theorem agrees (h : 0 ≤ added ∧ added ≤ 1) (p : P) (small : p.squares.card ≤ 1)
    (full : ∀ i ∈ p.squares, LifecycleClick.missing saved (cat.get i).1.rowId (cat.get i).1 = ∅)
    (x z : Finset (Fin 3)) :
    (forecast view cat saved).mass p x z = (Q added h).mass p x z := by
  by_cases phase : p.phase = .justHanded
  · haveI : Nonempty Id := ⟨SituatedTypingChoice.Forecast.a⟩
    rcases Finset.card_le_one_iff_subset_singleton.mp small with ⟨i,sub⟩
    by_cases has : i ∈ p.squares
    · have eq := Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr has)
      rw [single _ _ _ _ _ _ phase noTyped i eq freeSaved,Q,SituatedTypingChoice.Forecast.slot _ _ _ _ _ phase eq]
      rw [yields,SituatedMissionTrial.full _ _ (full i has)]
      norm_num [requestChance,LifecycleClick.typingBelief,saved,added,bound,provisional]
      rfl
    · have empty : p.squares = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun j hj => has ((Finset.mem_singleton.mp (sub hj)) ▸ hj)
      rw [unchanged _ _ _ _ _ _ (.inr ⟨noTyped,empty⟩),Q,
        SituatedTypingChoice.Forecast.noSlot _ _ _ _ (.inr empty)]
  · rw [unchanged _ _ _ _ _ _ (.inl phase),Q,SituatedTypingChoice.Forecast.noSlot _ _ _ _ (.inl phase)]
def typedRow (b : ℚ) := { other with
  hole := { other.hole with typing := .typed "Jobs clash." }
  belief := some b }
def mixed (b : ℚ) : SavedOn (Fin 3) :=
  ⟨{ two with rows := [row input,typedRow b]
              wantOf := fun i => if i = "initial" then {2} else {1} },[],[],none⟩
def oneFit : LifecycleFirstFit.Catalogue (Fin 3) := [(alt,.fits)]
abbrev k : SituatedMissionTrial.I oneFit := ⟨0,by decide⟩
theorem openRow : SituatedMissionTrial.eligible view oneFit (mixed (9/10)) k (row input) := by
  have e := SituatedTypingChoice.Forecast.eligible.2
  refine ⟨by simp [mixed],?_,rfl,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
    fun _ => ⟨⟨by simp [mixed],rfl⟩,by simp [row],rfl,rfl⟩,?_,e.fresh,?_⟩
  · simp [mixed,typedRow,other,row]
  · simp [mixed,two,mission,ctx0,typedRow,other,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  · simp [oneFit,mixed,two,mission,ctx0,typedRow,other,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,alt,LifecycleFirstFit.Example.pattern,k]
  · simp [mixed,typedRow,other,row,oneFit,k,alt,LifecycleFirstFit.Example.pattern]
theorem scalar (b : ℚ) : prior (mixed b) (.attemptFill "other") = b := rfl
theorem menuRow (b : ℚ) (i : String) :
    Action.attemptFill i ∈ actions view (mixed b) ↔ i = "other" := by
  simp [actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.canFill,
    LifecycleHoleRows.Available,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
    mixed,typedRow,other,row,two,mission,ctx0,Finset.subset_iff]
  grind

theorem offeredRow (b : ℚ) (win : beats (mixed b) "other") : attempts view (mixed b) = {"other"} := by
  ext i
  rw [offered,menuRow,Finset.mem_singleton]
  exact ⟨And.left,fun e => ⟨e,e.symm ▸ win⟩⟩

theorem failedHand (z : Finset (Fin 3)) :
    (forecast view oneFit (mixed (1/10))).mass (step .handOver start) ∅ z =
      if z = ∅ then 1 else 0 := by
  apply failed _ _ _ _ _ _ rfl _ rfl
  intro i hi
  rw [(menuRow _ _).mp hi, scalar]

def another := { typedRow (1/10) with
  hole := { (typedRow (1/10)).hole with id := "another" } }
def twoFailed : SavedOn (Fin 3) :=
  ⟨{ (mixed (1/10)).mission with
      rows := [row input,typedRow (1/10),another]
      wantOf := fun i => if i = "another" then {0} else (mixed (1/10)).mission.wantOf i },
    [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)],[],none⟩

def twoView : ViewOn (Fin 3) := { view with entries := LifecycleClick.samples [LifecycleClick.key alt] }

theorem twoRetries :
    (∀ i, Action.attemptFill i ∈ actions twoView twoFailed ↔ i = "other" ∨ i = "another") ∧
    Action.typeHole "initial" (LifecycleClick.key alt) ∈ actions twoView twoFailed ∧
    ∀ z, (forecast twoView oneFit twoFailed).mass (step .handOver start) ∅ z =
      if z = ∅ then 1 else 0 := by
  have fit : SituatedMissionTrial.eligible twoView oneFit twoFailed k (row input) := by
    have e := openRow
    refine ⟨by simp [twoFailed],?_,rfl,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      fun _ => ⟨⟨by simp [twoFailed],rfl⟩,by simp [row],rfl,rfl⟩,?_,e.fresh,?_⟩
    · simp [twoFailed,another,typedRow,other,row]
    · simp [twoFailed,another,mixed,two,mission,ctx0,typedRow,other,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    · simp [twoFailed,another,mixed,two,mission,ctx0,typedRow,other,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
        Finset.subset_iff,alt,LifecycleFirstFit.Example.pattern,oneFit,k]
    · simp [twoFailed,another,mixed,typedRow,other,row,oneFit,k,alt,LifecycleFirstFit.Example.pattern]
  have menu (i : String) : Action.attemptFill i ∈ actions twoView twoFailed ↔ i = "other" ∨ i = "another" := by
    simp [actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      twoFailed,another,mixed,typedRow,other,row,two,mission,ctx0,Finset.subset_iff]
    grind
  refine ⟨menu, ?_, fun z => failed _ _ _ _ _ _ rfl ?_ rfl⟩
  · have offers := LifecycleClick.offers twoView twoFailed (row input) (fit.work "")
      (by simp [twoFailed,another,mixed,two,mission,ctx0,typedRow,other,row,LifecycleClick.settled,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff])
      (by simp [twoFailed,another,typedRow,other,row])
    rw [show "initial" = (row input).hole.id from rfl, offers.1]
    have named : LifecycleClick.heldFit twoView twoFailed (row input).hole.id alt "Separate jobs" :=
      ⟨⟨rfl,rfl,by simp [twoView,LifecycleClick.key]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
        by simp [LifecycleClick.refused,twoFailed]⟩
    have full : LifecycleClick.missing twoFailed (row input).hole.id alt = ∅ := by
      simp [LifecycleClick.missing,LifecycleClick.finish,twoFailed,another,mixed,two,mission,ctx0,typedRow,other,row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,alt,LifecycleFirstFit.Example.pattern]
    exact ((LifecycleClick.offersTyping _ _ _ _ _).mp (LifecycleClick.restoredTyping _ named
      (LifecycleFirstFit.transfer fit rfl) full)).2
  · intro i hi
    rcases (menu i).mp hi with rfl|rfl <;> rfl

theorem high : beats (mixed (9/10)) "other" := by
  rw [beats,LifecycleClick.beats,scalar]
  exact LifecycleClick.monotoneWin (by norm_num) LifecycleClick.winsHalf

theorem highIn (i : String) (h : Action.attemptFill i ∈ actions c s)
    (b : prior s (.attemptFill i) = 9/10)
    (base : (s.current.getD LifecyclePreferenceTable.startReadout).learned = none) : i ∈ attempts c s := by
  refine (offered c s i).mpr ⟨h,?_⟩
  rw [beats,LifecycleClick.beats,b]
  exact LifecycleClick.liveMonotone _ base (by norm_num) (LifecycleClick.liveHalf _ base)

theorem mixedFree (b : ℚ) : free (mixed b) := by simp [free,mixed,typedRow,other,row]

theorem handMass (z : Finset (Fin 3)) :
    (forecast view oneFit (mixed (9/10))).mass (step .handOver start) ∅ z =
      (if z = ∅ then 9/50 else 0) + (if z = {1} then 41/50 else 0) := by
  rw [typed _ _ _ _ _ _ rfl rfl "other" (offeredRow _ high) (mixedFree _)]
  rw [show (mixed (9/10)).mission.wantOf "other" = {1} from rfl,rate,passing,scalar]
  norm_num [mix,bound]
theorem beliefMatters :
    (forecast view oneFit (mixed (9/10))).mass (step .handOver start) ∅ ∅ ≠
    (forecast view oneFit (mixed (1/10))).mass (step .handOver start) ∅ ∅ := by
  rw [handMass,failedHand]
  norm_num

theorem jointMass (z : Finset (Fin 3)) :
    (forecast view oneFit (mixed (9/10))).mass (step .handOver (step (.addSquare k) start)) ∅ z =
      (if z = ∅ then 27/200 else 0) + (if z = {1} then 123/200 else 0) +
      (if z = {2} then 9/200 else 0) + (if z = {1,2} then 41/200 else 0) := by
  simp only [forecast,predict,contextFree _ _ (mixedFree _),if_pos (show (step .handOver (step (.addSquare k) start)).phase =
    .justHanded from rfl),units,offeredRow _ high,show (step .handOver (step (.addSquare k) start)).squares =
    {k} from rfl,Finset.image_singleton,Finset.singleton_union,pairMass _ _ _ _ (Sum.inl "other") (Sum.inr k) (by simp)]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [show (mixed (9/10)).mission.wantOf "other" = {1} from rfl,rate,passing,scalar,
    show yields oneFit (mixed (9/10)) k = {2} from by
      rw [yields,SituatedMissionTrial.full]
      · rfl
      · simp [LifecycleClick.missing,mixed,k,oneFit,alt,LifecycleFirstFit.Example.pattern],
    show requestChance (mixed (9/10)) (oneFit.get k).1.rowId = added by
      norm_num [requestChance,LifecycleClick.typingBelief,mixed,bound,provisional,added],added,fresh]
  norm_num [bound]
end Example
end
namespace DependencyCases
open LifecycleClick.NeedsExample LifecycleHoleRows.Apparatus
open LifecycleClick (finish)
open LifecycleHoleRows (Row)
open LifecycleHoleContext (fill)
open LifecycleHoleContext.Example

theorem pendingGain (v : ViewOn (Fin 3)) (k : String) :
    result (pendingA9 v k) (pendingA9 v k) {"A1"} (fun _ => none) ∅ = {0,1} := by
  let s := pendingA9 v k
  have before : finish s = ∅ := (overlapOpen v k).2.2.2.1
  have rows : s.mission.rows = [a1 k,a5 k,passed k] := (rowsAfter v k).2.1
  have goals : s.mission.wantOf = (LifecycleClick.NeedsExample.overlap k).mission.wantOf := (sameGoals v k).2.1
  have given : s.mission.stated = statedFacts := (sameGoals v k).2.2.2.1
  have gain : finish (written s {"A1"} (fun _ => none)) = finish (fixedA1 v k) := by
    let t := written s {"A1"} (fun _ => none)
    let f := fun r : Row => if r.hole.id = "A1" then {r with belief := some (9/10)} else r
    have same : (fixedA1 v k).mission.rows = t.mission.rows.map f := by
      rw [(rowsAfter v k).2.2,show t.mission.rows = s.mission.rows.map (fun r => mark (V := Fin 3) r {"A1"} (fun _ => none)) from rfl,rows]
      simp [f,mark,a1,a5,passed,a9,repaired,fill]
    have sameGoals' : (fixedA1 v k).mission.wantOf = t.mission.wantOf := (sameGoals v k).2.2.1.trans goals.symm
    have stated : (fixedA1 v k).mission.stated = t.mission.stated := (sameGoals v k).2.2.2.2.trans given.symm
    have credit := LifecycleClick.creditMap t (fixedA1 v k) f same sameGoals' stated
      (fun r => by unfold f; split <;> exact ⟨rfl,rfl,rfl,rfl⟩)
    ext i
    rw [finish,finish,LifecycleFirstFit.factsHeld,LifecycleFirstFit.factsHeld,same,sameGoals',stated]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨r,hr,c,hv⟩
      exact ⟨f r,List.mem_map_of_mem hr,(credit r).mpr c,by unfold f; split <;> exact hv⟩
    · rintro ⟨r,hr,c,hv⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
      exact ⟨b,hb,(credit b).mp c,by unfold f at hv; split at hv <;> exact hv⟩
  rw [result,show finish (pendingA9 v k) = ∅ from before,gain]
  simp [(overlapDone v k).2]

end DependencyCases

end DarkTower.WarMachine.SituatedHandOver
