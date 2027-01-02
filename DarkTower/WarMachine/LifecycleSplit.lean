import DarkTower.WarMachine.LifecycleClick
import DarkTower.WarMachine.LifecycleProperties

/-! # Judged splits (provisional on V-LEAN-63)

The click sees only the open work. The split record retains the parent and
the assembly. The judge decides the text, while the model checks fact
coverage and multiplies part beliefs. A dependent part's belief is its
chance given what it assumes. The feasibility reading updates the fill belief.
Credit waits for the needs to be settled. The ledger checks the work revision
before a fill can count. A completed parent returns once alongside its parts.
The click now saves the entries, checks revisions and restores completed
parents. Choosing to split still belongs to the plan.
-/
namespace DarkTower.WarMachine.LifecycleSplit
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleClick LifecycleHoleContext
open LifecycleFirstFit (DistinctGoals CitedFit)
open LifecyclePatternInput (FittedPattern)
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem cut_pos {b : ℚ} (lo : 0 ≤ b) {n i : ℕ} (hi : i < n) : 0 < cut b n i := by
  have h : (i:ℚ) < n := by exact_mod_cast hi
  have : 0 < n := by omega
  unfold cut
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) i) lo]

theorem ratios_product {b : ℚ} (lo : 0 ≤ b) (n k : ℕ) (hk : k ≤ n) :
    (ratios b n k).prod = cut b n k := by
  induction k with
  | zero => simp [ratios,cut]
  | succ i ih =>
    rw [ratios,List.prod_append,List.prod_singleton,ih (by omega)]
    exact mul_div_cancel₀ _ (cut_pos lo (show i < n by omega)).ne'

theorem shares_product (b : ℚ) (n : ℕ) (hn : n ≠ 0) : (shares b n).prod = b := by
  rw [shares,if_neg hn]
  split
  · rename_i h
    rw [List.prod_replicate,h.choose_spec.2]
  · split
    · simp
    · rename_i h
      rw [ratios_product (le_of_not_gt h) n n le_rfl,cut,mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
      ring

theorem shares_inside {b : ℚ} (lo : 0 < b) (hi : b < 1) {n : ℕ} (hn : n ≠ 0)
    (x : ℚ) (hx : x ∈ shares b n) : 0 < x ∧ x < 1 := by
  rw [shares,if_neg hn] at hx
  split at hx
  · rename_i h
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
    have e := h.choose_spec.2
    exact ⟨(pow_lt_pow_iff_left₀ le_rfl h.choose_spec.1 hn).mp (by rw [e,zero_pow hn]; exact lo),
      (pow_lt_pow_iff_left₀ h.choose_spec.1 zero_le_one hn).mp (by rw [e,one_pow]; exact hi)⟩
  rw [if_neg lo.not_gt] at hx
  have bound (i : ℕ) (h : i ≤ n) : 0 < cut b n i := by
    rcases h.eq_or_lt with rfl|lt
    · rw [cut,mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
      linarith
    · exact cut_pos lo.le lt
  suffices ∀ k ≤ n, x ∈ ratios b n k → 0 < x ∧ x < 1 from this n le_rfl hx
  intro k hk
  induction k with
  | zero => simp [ratios]
  | succ i ih =>
    rw [ratios,List.mem_append,List.mem_singleton]
    rintro (h|rfl)
    · exact ih (by omega) h
    have pos := bound i (by omega)
    refine ⟨div_pos (bound _ hk) pos,(div_lt_one pos).mpr ?_⟩
    simp only [cut,Nat.cast_add,Nat.cast_one]
    have hn' : 0 < (n:ℚ) := by positivity
    rw [sub_lt_sub_iff_left,div_lt_div_iff_of_pos_right hn']
    nlinarith

theorem shares_equal (q : ℚ) (hq : 0 ≤ q) (n : ℕ) (hn : n ≠ 0) :
    shares (q ^ n) n = List.replicate n q := by
  have h : ∃ t : ℚ, 0 ≤ t ∧ t ^ n = q ^ n := ⟨q,hq,rfl⟩
  rw [shares,if_neg hn,dif_pos h,(pow_left_inj₀ h.choose_spec.1 hq hn).mp h.choose_spec.2]

theorem passiveMentioned (s : SavedOn V) (e : EntryOn V) (h : Passive e) :
    (appendPassive s e).trail.flatMap mentioned = s.trail.flatMap mentioned := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,mentioned]

theorem passiveParent (s : SavedOn V) (e : EntryOn V) (h : Passive e) (r : Row) :
    parentStatement (appendPassive s e) r = parentStatement s r := by
  let read (l : List (EntryOn V)) :=
    match l.head? with
    | some (.conditions a) =>
      if r.hole.id = "initial" ∧ r.hole.place.reading.contentHash = a.textHash then some a else none
    | _ => none
  have observe (p : Prop) [Decidable p] (x y : List (EntryOn V)) :
      read (if p then x else y) = if p then read x else read y := by
    by_cases hp : p
    · exact (congrArg read (if_pos hp)).trans (if_pos hp).symm
    · exact (congrArg read (if_neg hp)).trans (if_neg hp).symm
  have eq (l : List (EntryOn V)) (named : Bool) :
      read (preamble (l ++ [e]) named) = read (preamble l named) := by
    induction l generalizing named with
    | nil =>
      rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp only [List.nil_append,preamble,observe] <;> try split
      all_goals rfl
    | cons a l ih =>
      cases a <;> simp only [List.cons_append,preamble,observe] <;> try split
      all_goals first | exact ih _ | rfl
  exact eq s.trail false

theorem returnMentioned (s : SavedOn V) (ds : ReturnReasons) (heldResult : Bool) :
    (appendReturn s ds heldResult).trail.flatMap mentioned = s.trail.flatMap mentioned := by
  simp [appendReturn,mentioned]

theorem returnParent (s : SavedOn V) (ds : ReturnReasons) (heldResult : Bool) (r : Row) :
    parentStatement (appendReturn s ds heldResult) r = parentStatement s r := by
  exact passiveParent s _ (.inl ⟨_,_,rfl⟩) r

theorem splitFit.one {l : Ledger V} {p : Proposal V} {q : FittedPattern V}
    {v : DarkTower.AIF.CascadeBuild.Verdict} (h : splitFit l p q v) :
    ∃ x hx, citedAt l p q v x hx := by
  obtain ⟨x,mem⟩ := h.1
  exact ⟨x,by simp [mem],h.2.1 _ _⟩

theorem passiveSingleMiss (c : ViewOn V) (s : SavedOn V) (e : EntryOn V)
    (quiet : LifecycleClick.Passive e) (r : Row) :
    singleMiss c (appendPassive s e) r ↔ singleMiss c s r := by
  rcases quiet with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [singleMiss,appendPassive,owed,finish]

theorem noList (c : ViewOn V) (s : SavedOn V) (r : Row) (h : parentStatement s r = none)
    (no : ¬ workerReady c s r) : ¬ canAsk c s r := by
  rintro (⟨_,_,list,eq,_⟩|ready)
  · simp [h] at eq
  · exact no ready

/-- A rejected typing does not supply a missing parent statement. -/
theorem missingStatement (s : SavedOn V) (r : Row)
    (one : s.mission.rows = [r]) (openRow : r.hole.typing = .untyped)
    (missing : parentStatement s r = none) (p : Proposal V) : ¬ Valid ⟨s⟩ p := by
  intro valid
  obtain ⟨t,here,source⟩ := valid.available.1
  rw [one] at here
  obtain rfl := List.mem_singleton.mp here.1
  rcases source with same|⟨_,list,eq,_⟩
  · have typed := valid.typed
    simp [← same,openRow,Hole.fillClaim] at typed
  · simp [missing] at eq

theorem emptyList (x : LifecycleStart.StartInput) (v : V) (l : JudgedList V)
    (empty : l.goals.card = 0) :
    resumeOn x v none (some l) = fresh x v ∧
    parentStatement (resumeOn x v none (some l)) (LifecycleStart.row x) = none ∧
    ∀ p : Proposal V, ¬ Valid ⟨resumeOn x v none (some l)⟩ p := by
  have bad : l.issue x.text.contentHash ≠ none := fun h => (by omega : ¬ 1 ≤ l.goals.card) (l.enough h)
  rw [show resumeOn x v none (some l) = fresh x v by simp [resumeOn,bad]]
  exact ⟨rfl,rfl,missingStatement _ _ rfl rfl rfl⟩

theorem singleList (x : LifecycleStart.StartInput) (v : V) (l : JudgedList V)
    (ok : l.issue x.text.contentHash = none) (one : l.goals.card = 1) :
    let s := resumeOn x v none (some l)
    s.trail = [.conditions l] ∧ s.mission.wantOf "initial" = l.goals ∧
    parentStatement s (LifecycleStart.row x) = some l ∧
    (fromList (LifecycleStart.row x) l).hole.typing =
      .typed (String.intercalate "\n" ((l.conditions.filter fun q => !q.ticked).map (·.words))) := by
  have pin : l.textHash = x.text.contentHash := by
    by_contra h
    simp [JudgedList.issue,h] at ok
  simp [resumeOn,ok,parentStatement,LifecycleStart.row,pin,fromList,one]

theorem noEarlyAsk (c : ViewOn V) (x : LifecycleStart.StartInput) (v : V) (r : Row) :
    ¬ canAsk c (fresh x v) r := by
  rintro (h|h)
  · obtain ⟨_,_,l,read,_⟩ := h
    simp [parentStatement,fresh,freshFor] at read
  · cases t : r.hole.typing <;> simp [workerReady,reported,workerHistory,t,fresh] at h

theorem askParent {c : ViewOn V} {s : SavedOn V} {r : Row} (h : canAsk c s r)
    (names : namesPresent s) :
    ∃ parent, availableParent s parent ∧ parent.hole.id = r.hole.id ∧
      parent.belief.getD provisional.adequacy = r.belief.getD provisional.adequacy := by
  rcases h with h|h
  · obtain ⟨list,read,ok,goals⟩ := h.2.2
    rw [← h.1.2.1] at ok
    exact ⟨fromList r list,⟨⟨r,h.2.1.1,.inr ⟨h.1.2.2.1,list,read,ok,goals,r.hole.place.reading,rfl,rfl⟩⟩,names⟩,rfl,rfl⟩

  · exact ⟨r,⟨⟨r,h.1.1,.inl rfl⟩,names⟩,rfl,rfl⟩

theorem splitJudge {l : Ledger V} {c : ViewOn V} {p : Proposal V} {q : FittedPattern V} {v}
    (h : Fitted l p) (listed : listedSplit c p) (fit : p.fit = some (q,v)) :
    q.judge ≠ q.fitter ∧ mayJudge c l.saved q.patternHash q.judge := by
  obtain ⟨u,w,eq,_,cited,_⟩ := h
  obtain ⟨_,u',w',eq',_,no⟩ := listed
  cases eq.symm.trans fit
  cases eq'.symm.trans fit
  obtain ⟨x,hx⟩ := cited.1
  obtain ⟨_,_,proof⟩ := cited.2.1 x (by simp [hx])
  have judge := LifecycleFirstFit.judge_differs proof
  exact ⟨judge,by rw [mayJudge,no,cited.2.2]; rfl⟩

theorem listedKey {c : ViewOn V} {p : Proposal V} (h : listedSplit c p) :
    ∃ k ∈ c.library, p.fit.map (fun x => key x.1) = some k := by
  obtain ⟨_,q,v,eq,listed⟩ := h
  exact ⟨key q,listed.1.2.2,by rw [eq]; rfl⟩

theorem unlisted {c : ViewOn V} {p : Proposal V} {q : FittedPattern V} {v}
    (fit : p.fit = some (q,v)) (missing : key q ∉ c.library) : ¬ listedSplit c p := by
  rintro ⟨_,t,w,e,h⟩
  cases e.symm.trans fit
  exact missing h.1.2.2

theorem typedParent (s : SavedOn V) (r : Row) (ok : Available s.mission.rows r)
    (names : namesPresent s) : availableParent s r :=
  ⟨⟨r,ok,.inl rfl⟩,names⟩

theorem dangling {l : Ledger V} {p : Proposal V} {r : Row} (hr : r ∈ l.saved.mission.rows)
    {i : String} (hi : i ∈ r.needs.getD []) (bad : ∀ t ∈ l.saved.mission.rows, t.hole.id ≠ i) :
    ¬ Valid l p := by
  intro ok
  obtain ⟨t,ht,eq⟩ := ok.available.2 r hr i hi
  exact bad t ht eq

theorem splitOpen (l : Ledger V) (p : Proposal V) {n : ℕ} (ok : accepts l p n)
    (openParts : ¬ complete (install l.saved p) p)
    (earlier : ∀ e ∈ l.splits, e.active = true → ¬ complete (install l.saved p) e.proposal) :
    (split l p n).saved.mission = (install l.saved p).mission := by
  rw [split,if_pos ok]
  let s : SavedOn V := {install l.saved p with splits := l.splits ++ [⟨{l.saved with current := none},p,decide (accepts l p n),
       if p.review.isSome then p.parts.map Part.posterior else p.parts.map Part.share,false⟩]}
  have step (es : List (Entry V)) (h : ∀ e ∈ es, e.active = true → ¬ complete (install l.saved p) e.proposal) :
      es.foldr (fun e t => if e.active then restoreRows t e.proposal else t) s = s := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
      split
      · rename_i yes
        rw [restoreRows,if_neg (fun m => h e List.mem_cons_self yes m.1)]
      · rfl
  change (restoreCompleted s).mission = _
  suffices restoreCompleted s = s by rw [this]
  apply step
  intro e he
  rcases List.mem_append.mp he with old|new
  · exact earlier _ old
  · rw [List.mem_singleton.mp new]; exact fun _ => openParts

theorem splitEntries (l : Ledger V) (p : Proposal V) (n : ℕ := spareNames) :
    (split l p n).splits = l.splits ++ [⟨{l.saved with current := none},p,decide (accepts l p n),
       if p.review.isSome then p.parts.map Part.posterior else p.parts.map Part.share,false⟩] := by
  rw [split]
  dsimp only [Ledger.splits]
  split
  · exact restoreSplits _
  · rfl

theorem noSpare (s : SavedOn V) (p : Proposal V) (empty : reservedNames s = ∅)
    (old : ∀ a ∈ p.parts, a.goal ⊆ rowFacts s) : namesOK s p := by
  have none : newNames s p = ∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    apply Finset.Subset.trans _ Finset.subset_union_left
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact old a (List.mem_toFinset.mp ha) hx
  simp [namesOK,empty,none]

theorem sameDraft (p : Proposal V) : p.draft.parts.map Part.share = p.parts.map Part.share := by
  simp [Proposal.draft,List.map_map,Function.comp_def]

theorem pendingOnly {c : ViewOn V} {s : SavedOn V} {id : String} {p : Proposal V}
    (h : p ∈ pending c s id) :
    (∃ ds, EntryOn.proposals id c.textHash ds ∈ s.trail ∧ p ∈ ds) ∧ ¬ reviewedName s id p.name := by
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp h
  cases e <;> try simp at hp
  rename_i row pin ds
  obtain ⟨⟨rfl,rfl⟩,mem,openName⟩ := hp
  exact ⟨⟨ds,he,mem⟩,openName.1⟩

theorem superseded {c : ViewOn V} {s : SavedOn V} {id : String}
    {p : Proposal V} {a : Part V} (ha : a ∈ p.parts) (taken : a.id ∈ used ⟨s⟩) :
    p ∉ pending c s id := by
  intro h
  obtain ⟨e,_,hp⟩ := List.mem_flatMap.mp h
  cases e <;> try simp at hp
  rename_i row pin ds
  obtain ⟨_,_,openName⟩ := hp
  exact openName.2.2.1 a ha taken
theorem stillAvailable {c : ViewOn V} {s : SavedOn V} {id : String} {p : Proposal V}
    (h : p ∈ pending c s id) : availableParent s p.parent := by
  obtain ⟨e,_,hp⟩ := List.mem_flatMap.mp h
  cases e <;> try simp at hp
  rename_i row pin ds
  obtain ⟨_,_,openName⟩ := hp
  exact openName.2.2.2

theorem pendingIff (c : ViewOn V) (s : SavedOn V) (id : String) (p : Proposal V) :
    p ∈ pending c s id ↔
      (∃ drafts, EntryOn.proposals id c.textHash drafts ∈ s.trail ∧ p ∈ drafts) ∧
        ¬reviewedName s id p.name ∧ sharesMatch s p ∧ (∀ a ∈ p.parts, a.id ∉ used ⟨s⟩) ∧ availableParent s p.parent := by
  constructor
  · intro h
    obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp h
    cases e <;> try simp at hp
    rename_i row pin drafts
    obtain ⟨⟨rfl,rfl⟩,mem,ok⟩ := hp
    exact ⟨⟨drafts,he,mem⟩,ok⟩
  · rintro ⟨⟨drafts,he,mem⟩,ok⟩
    refine List.mem_flatMap.mpr ⟨_,he,?_⟩
    dsimp only
    rw [if_pos (show id = id ∧ c.textHash = c.textHash from ⟨rfl,rfl⟩)]
    exact List.mem_filter.mpr ⟨mem,decide_eq_true ok⟩

theorem absentDraft (c : ViewOn V) (s : SavedOn V) (id : String) (p : Proposal V)
    (gone : ∀ r ∈ s.mission.rows, r.hole.id ≠ p.parent.hole.id) :
    p ∉ pending c s id := by
  intro h
  obtain ⟨⟨r,hr,hit⟩,_⟩ := stillAvailable h
  apply gone r hr.1
  rcases hit with same|⟨_,list,_,_,_,old,_,eq⟩
  · exact congrArg (·.hole.id) same
  · rw [eq];rfl

theorem pendingAfter {c : ViewOn V} {s : SavedOn V} {r : Row} {ds : List (Proposal V)}
    (ok : draftBatch c s r ds) :
    pending c {s with trail := s.trail ++ [.proposals r.hole.id c.textHash ds]} r.hole.id = ds := by
  unfold pending
  rw [List.flatMap_append]
  have same : reviewedName {s with trail := s.trail ++ [.proposals r.hole.id c.textHash ds]} r.hole.id =
      reviewedName s r.hole.id := by
    funext name
    simp [reviewedName]
  have parent : r.hole.id ∈ used ⟨s⟩ := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ds ok.2.1
    have d := ok.2.2.2.2 p hp
    obtain ⟨t,ht,eq⟩ := d.2.2.2.2.2.available.1
    simp only [used,List.mem_append,List.mem_map]
    exact .inl (.inl ⟨t,ht.1,(parentFields _ _ _ eq).1.trans d.2.1⟩)
  have names (i : String) : i ∈ used ⟨{s with trail := s.trail ++ [.proposals r.hole.id c.textHash ds]}⟩ ↔ i ∈ used ⟨s⟩ := by
    simp only [used,Ledger.splits,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,mentioned,
      List.append_nil,List.mem_append,List.mem_singleton] at parent ⊢
    constructor
    · rintro ((old|(old|same))|old)
      · exact .inl (.inl old)
      · exact .inl (.inr old)
      · exact same.symm ▸ parent
      · exact .inr old
    · rintro ((old|old)|old)
      · exact .inl (.inl old)
      · exact .inl (.inr (.inl old))
      · exact .inr old
  have shares : sharesMatch {s with trail := s.trail ++ [.proposals r.hole.id c.textHash ds]} =
      sharesMatch s := rfl
  have keep : availableParent {s with trail := s.trail ++ [.proposals r.hole.id c.textHash ds]} =
      availableParent s := by
    have sameList (t : Row) : parentStatement {s with trail := s.trail ++
        [.proposals r.hole.id c.textHash ds]} t = parentStatement s t := by
      let read (l : List (EntryOn V)) :=
        match l.head? with
        | some (.conditions a) =>
          if t.hole.id = "initial" ∧ t.hole.place.reading.contentHash = a.textHash then some a else none
        | _ => none
      have observe (p : Prop) [Decidable p] (x y : List (EntryOn V)) :
          read (if p then x else y) = if p then read x else read y := by
        by_cases hp : p
        · exact (congrArg read (if_pos hp)).trans (if_pos hp).symm
        · exact (congrArg read (if_neg hp)).trans (if_neg hp).symm
      have eq (es : List (EntryOn V)) (named : Bool) :
          read (preamble (es ++ [.proposals r.hole.id c.textHash ds]) named) =
            read (preamble es named) := by
        induction es generalizing named with
        | nil => rfl
        | cons e es ih =>
          cases e <;> simp only [List.cons_append,preamble,observe] <;> try split
          all_goals first | exact ih _ | rfl
      exact eq s.trail false
    funext row
    unfold availableParent parentOn
    simp only [sameList]
    rfl
  simp only [same,shares,names,keep]
  change pending c s r.hole.id ++ _ = ds
  rw [ok.1.2.1]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.filter_eq_self.mpr
  intro p hp
  have d := ok.2.2.2.2 p hp
  have valid := d.2.2.2.2.2
  refine decide_eq_true ⟨d.2.2.2.1,valid.shares,fun a ha => (valid.parts a ha).2.1,?_⟩
  exact valid.available

theorem noSecondAsk {c : ViewOn V} {s : SavedOn V} {r : Row} {ds : List (Proposal V)}
    (ok : draftBatch c s r ds) :
    ¬ askNow c {s with trail := s.trail ++ [.proposals r.hole.id c.textHash ds]} r := by
  intro h
  exact ok.2.1 ((pendingAfter ok).symm.trans h.2.1)

theorem closed (c : ViewOn V) (l : Ledger V) (p : Proposal V) (ds : Proposal V)
    (same : ds.name = p.name) : ds ∉ pending c (split l p).saved p.parent.hole.id := by
  intro h
  apply (pendingOnly h).2
  rw [same]
  exact .inl ⟨_,(splitEntries l p).symm ▸ List.mem_append_right _ (List.mem_singleton_self _),rfl,rfl⟩

theorem joinedPart (s : SavedOn V) (p : Proposal V) (r : Row)
    (part : r.hole.id ∈ p.parts.map Part.id) : joined s p r = r := by
  simp [joined,part]

theorem restoredRows (s : SavedOn V) (p : Proposal V) :
    (restoreRows s p).mission.rows.map (·.hole.id) =
      if complete s p ∧ absent s p then p.parent.hole.id :: s.mission.rows.map (·.hole.id)
      else s.mission.rows.map (·.hole.id) := by
  unfold restoreRows
  split
  · simp [parentId,List.map_map,Function.comp_def,(joinedFields s p _).1]
  · rfl

theorem restoreOnce (s : SavedOn V) (p : Proposal V) :
    restoreRows (restoreRows s p) p = restoreRows s p := by
  unfold restoreRows
  split
  · rename_i h
    rw [if_neg]
    exact fun a => a.2 _ (List.mem_cons_self) (parentId s p)
  · rfl

/-- The selected action and the split entry are available together here.
The complete answer remains in the ordinary rejection trail. -/
def work (view : ViewOn V) (l : Ledger V) (v : VerdictOn V) : Ledger V :=
  ⟨click view l.saved v⟩

variable {l : Ledger V} {p : Proposal V}

theorem reportHasNoRevision (view : ViewOn V) (id q worker reason receipt : String) (ids : List String) :
    (work view l (.notDone id q worker reason receipt ids)).saved =
      apply view l.saved (choose view l.saved) (.notDone id q worker reason receipt ids) := by
  rfl

theorem refusedRevision (view : ViewOn V) (q : HoleStatement) (o : HoleObservation)
    (ids : List String) (chosen : choose view l.saved = .attemptFill o.holeId)
    (same : repeatedRevision l.saved o.holeId o) :
    (work view l (.fill q o ids)).saved.mission = l.saved.mission ∧
    (work view l (.fill q o ids)).saved.trail = l.saved.trail ++
      [.rejected (.attemptFill o.holeId) .reusedRevision (.fill q o ids)] := by
  simp [work,click,chosen,apply,same]

theorem keepsRecord (view : ViewOn V) (v : VerdictOn V) (plain : v.plain := by simp [VerdictOn.plain]) : (work view l v).splits = l.splits :=
  applySplits _ _ _ _ (choiceDoesNotReview _ _ _ plain)

def UniqueIds (rs : List Row) := (rs.map (·.hole.id)).Nodup

theorem install_unique (ok : Valid l p) : UniqueIds (install l.saved p).mission.rows := by
  unfold UniqueIds
  rw [install, List.map_flatMap, List.nodup_flatMap]
  have fresh (r : Row) (hr : r ∈ l.saved.mission.rows) : r.hole.id ∉ p.parts.map Part.id := by
    intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    exact (ok.parts a ha).2.1 (by simp only [used,List.mem_append,List.mem_map]; exact .inl (.inl ⟨r,hr,eq.symm⟩))
  constructor
  · intro r _
    by_cases h : r.hole.id = p.parent.hole.id
    · simp only [replace,h,if_true,List.map_map]
      exact ok.ids
    · simp [replace,h]
  · have pairs := List.pairwise_map.mp ok.unique
    apply List.Pairwise.imp_of_mem _ pairs
    intro r t hr ht ne
    rw [Function.onFun,List.disjoint_left]
    by_cases x : r.hole.id = p.parent.hole.id <;> by_cases y : t.hole.id = p.parent.hole.id
    · exact (ne (x.trans y.symm)).elim
    · simpa [replace,x,y,List.map_map,Function.comp_def,child,route] using fresh t ht
    · simpa [replace,x,y,List.map_map,Function.comp_def,child,route] using fresh r hr
    · simp [replace,x,y,ne,route]

def claim (r : Row) : Option HoleStatement :=
  match r.hole.typing with
  | .untyped => none
  | .typed q | .filled q => some q

theorem restoredUnique (s : SavedOn V) (p : Proposal V) (old : UniqueIds s.mission.rows) :
    UniqueIds (restoreRows s p).mission.rows := by
  unfold UniqueIds
  rw [restoredRows]
  split
  · rename_i h
    refine List.nodup_cons.mpr ⟨?_,old⟩
    intro m
    obtain ⟨r,hr,id⟩ := List.mem_map.mp m
    exact h.2 r hr id
  · exact old

/-- The extra prefix consists only of parents of accepted entries. Work
retains every old id in order and every claim under its own id. -/
def Stable (es : List (Entry V)) (rs ts : List Row) :=
  (∃ extra : List String, ts.map (·.hole.id) = extra ++ rs.map (·.hole.id) ∧
    ∀ i ∈ extra, ∃ e ∈ es, e.active = true ∧ e.proposal.parent.hole.id = i) ∧
  (∀ r ∈ rs, ∀ q, claim r = some q → ∃ t ∈ ts, t.hole.id = r.hole.id ∧ claim t = some q) ∧
  UniqueIds ts

theorem Stable.trans {es : List (Entry V)} {rs ts us : List Row}
    (a : Stable es rs ts) (b : Stable es ts us) : Stable es rs us := by
  obtain ⟨x,hx,ex⟩ := a.1
  obtain ⟨y,hy,ey⟩ := b.1
  refine ⟨⟨y ++ x,by rw [hy,hx,List.append_assoc],fun i hi =>
    (List.mem_append.mp hi).elim (ey i) (ex i)⟩,fun r hr q h => ?_,b.2.2⟩
  obtain ⟨t,ht,id,c⟩ := a.2.1 r hr q h
  obtain ⟨u,hu,eq,d⟩ := b.2.1 t ht q c
  exact ⟨u,hu,eq.trans id,d⟩

theorem still (es : List (Entry V)) (rs : List Row) (ok : UniqueIds rs) : Stable es rs rs :=
  ⟨⟨[],rfl,by simp⟩,fun r hr _ h => ⟨r,hr,rfl,h⟩,ok⟩

theorem restoreStable (s : SavedOn V) (ok : UniqueIds s.mission.rows) :
    Stable s.splits s.mission.rows (restoreCompleted s).mission.rows := by
  have step (es : List (Entry V)) (included : es ⊆ s.splits) :
      Stable s.splits s.mission.rows
        (es.foldr (fun e t => if e.active then restoreRows t e.proposal else t) s).mission.rows := by
    induction es with
    | nil => exact still _ _ ok
    | cons e es ih =>
      rw [List.foldr_cons]
      have earlier := ih (fun _ m => included (List.mem_cons_of_mem _ m))
      split
      · rename_i yes
        apply earlier.trans
        let t := es.foldr (fun e z => if e.active then restoreRows z e.proposal else z) s
        have unique := restoredUnique t e.proposal earlier.2.2
        by_cases h : complete t e.proposal ∧ absent t e.proposal
        · refine ⟨⟨[e.proposal.parent.hole.id],?_,?_⟩,?_,unique⟩
          · rw [restoredRows,if_pos h]; rfl
          · intro i hi
            exact ⟨e,included List.mem_cons_self,yes,(List.mem_singleton.mp hi).symm⟩
          · intro r hr q c
            exact ⟨joined t e.proposal r,restoreMember t e.proposal r hr h,
              by rw [(joinedFields t e.proposal r).1],by simpa [claim,(joinedFields t e.proposal r).1] using c⟩
        · rw [restoreRows,if_neg h]
          exact still _ _ earlier.2.2
      · exact earlier
  exact step _ (List.Subset.refl _)

def selected : Action → Option String
  | .fitRow i | .typeHole i _ | .writePattern i | .attemptFill i | .askSplit i | .splitBy i _ => some i
  | _ => none

theorem preserves (view : ViewOn V) (s : SavedOn V) (a : Action) (v : VerdictOn V) (ok : UniqueIds s.mission.rows) (ordinary : ¬ reviewMove a v) :
    let ts := (apply view s a v).mission.rows
    Stable s.splits s.mission.rows ts := by
  have same := still s.splits _ ok
  have changeOne (f : Row → Row)
      (hid : ∀ r, (f r).hole.id = r.hole.id)
      (keep : ∀ r ∈ s.mission.rows, ∀ q, claim r = some q → claim (f r) = some q) :
      Stable s.splits s.mission.rows (s.mission.rows.map f) := by
    have ids : (s.mission.rows.map f).map (·.hole.id) = s.mission.rows.map (·.hole.id) := by
      rw [List.map_map]
      exact List.map_congr_left fun r _ => hid r
    refine ⟨⟨[],ids,by simp⟩,fun r hr q h => ⟨f r,List.mem_map_of_mem hr,hid r,keep r hr q h⟩,?_⟩
    unfold UniqueIds
    rw [ids]
    exact ok
  cases a <;> cases v <;> dsimp only [apply] <;> try exact same
  all_goals try exact (ordinary trivial).elim
  · split
    · exact same
    · rw [fitKeeps]; exact same
  · split <;> exact same
  · rename_i id k p q receipt d omitted words _
    split
    · rename_i h
      split
      case isFalse => exact same
      cases (typingRead d (omitted ∪ LifecycleClick.missing s id p)).1
      · let b := LifecycleFirstFit.breadcrumb h.choose p (fun _ => q) receipt .adequate
        refine changeOne (LifecycleFirstFit.replaceRow h.choose b) ?_ ?_
        · intro r
          by_cases eq : r.hole.id = h.choose.hole.id
          · rw [LifecycleFirstFit.replaceRow,if_pos eq]
            exact eq.symm
          · rw [LifecycleFirstFit.replaceRow,if_neg eq]
        · intro r hr statement hc
          have diff : r.hole.id ≠ h.choose.hole.id := by
            intro eq
            rw [h.choose_spec.1.unique r hr eq,claim,h.choose_spec.1.untyped] at hc
            contradiction
          rw [LifecycleFirstFit.replaceRow,if_neg diff]
          exact hc
      · exact same
    · split <;> exact same
  · split
    · exact same
    split
    · exact same
    · rename_i i q o ids review _ _ t find
      split
      · rename_i good
        have write (f : Row) (e : EntryOn V)
            (fixed : ∀ r ∈ s.mission.rows, ∀ q, claim r = some q →
              claim (if r.hole.id = f.hole.id then f else r) = some q) :
            Stable s.splits s.mission.rows (writeFill s f e).mission.rows := by
          refine changeOne _ ?_ fixed
          intro r
          by_cases eq : r.hole.id = f.hole.id <;> simp [eq]
        let final := finalVerdict o review
        have before : Stable s.splits s.mission.rows
            (writeFill s {t with hole := (if final.value = .passingWitness then {t.hole with typing := .filled q} else t.hole), belief := some (update (prior s (.attemptFill i)) final.value)}
              (.fill q final (prior s (.attemptFill i)) (update (prior s (.attemptFill i)) final.value) ids (auditOf s t o review))).mission.rows := by
          apply write
          intro r hr q hc
          by_cases eq : r.hole.id = t.hole.id
          · have e := List.inj_on_of_nodup_map ok hr good.1.1.1 eq
            subst r
            simp [claim,good.2.1] at hc
            cases final.value <;> simp [claim,good.2.1,hc]
          · cases final.value <;> simpa [eq] using hc
        split
        · rename_i h
          rw [if_pos h] at before
          exact before.trans (restoreStable _ before.2.2)
        · rename_i h
          rw [if_neg h] at before
          exact before
      · exact same

  · split
    · exact same
    split
    · exact same
    · rename_i t find
      split
      · rename_i good
        refine changeOne _ ?_ ?_
        · intro r
          split <;> simp_all
        · intro r hr q hc
          by_cases eq : r.hole.id = t.hole.id
          · have e := List.inj_on_of_nodup_map ok hr good.1.1.1 eq
            subst r
            simpa [claim] using hc
          · simpa [eq] using hc
      · exact same

  · split <;> exact same

/-- For an empty ledger the old fill equation holds verbatim, including an
invalid answer or a missing row. All other action branches use the same
write with the empty list carried along. -/
theorem withoutSplits (c : ViewOn V) (s : SavedOn V) (empty : s.splits = []) (i q : String)
    (o : HoleObservation) (ids : List String) (fresh : seenFill s i q o.artifactRevision = false)
    (plain : chanceReading s = none) :
    apply c s (.attemptFill i) (.fill q o ids) =
      match s.mission.rows.find? (fun r => r.hole.id == i) with
      | none => {s with trail := s.trail ++ [.rejected (.attemptFill i) .wrongRow (.fill q o ids)]}
      | some r =>
        if canFill s r i ∧ r.hole.typing = .typed q ∧
            o.holeId = i ∧ JudgeIndependent o ∧ o.instrument = provisional.instrument ∧ ids = assumed s r then
          let b := r.belief.getD provisional.adequacy
          let next := update b o.value
          let hole := if o.value = .passingWitness then { r.hole with typing := .filled q } else r.hole
          writeFill s { r with hole, belief := some next } (.fill q o b next ids)
        else {s with trail := s.trail ++ [.rejected (.attemptFill i)
          (if o.holeId = i then .invalidFill else .wrongRow) (.fill q o ids)]} := by
  simp only [apply,LifecycleSplit.noRepeated _ _ _ empty,fresh,Bool.false_eq_true,or_false,and_false,if_false,ordinaryVerdict,ordinaryAudit,and_true]
  cases found : s.mission.rows.find? (fun r => r.hole.id == i) with
  | none => rfl
  | some r =>
    have atRow : prior s (.attemptFill i) = r.belief.getD provisional.adequacy := by
      rw [priorWithoutReading _ _ plain]
      simp [found]
    simp only [atRow,Option.elim_none]
    split
    · split
      · exact LifecycleSplit.restoreEmpty _ (by exact empty)
      · rfl
    · rfl

theorem work_step (view : ViewOn V) (v : VerdictOn V) (ok : UniqueIds l.saved.mission.rows) (plain : v.plain := by simp [VerdictOn.plain]) :
    Stable l.splits l.saved.mission.rows (work view l v).saved.mission.rows :=
  preserves _ _ _ _ ok (choiceDoesNotReview _ _ _ plain)

theorem work_list (view : ViewOn V) (vs : List (VerdictOn V)) (ok : UniqueIds l.saved.mission.rows) (plain : ∀ v ∈ vs, v.plain) :
    Stable l.splits l.saved.mission.rows (vs.foldl (work view) l).saved.mission.rows := by
  induction vs generalizing l with
  | nil => exact still _ _ ok
  | cons v vs ih =>
    have step := work_step view v ok (plain _ List.mem_cons_self)
    have rest := ih step.2.2 (fun _ x => plain _ (List.mem_cons_of_mem _ x))
    rw [keepsRecord _ _ (plain _ List.mem_cons_self)] at rest
    exact step.trans rest

theorem part_statements (view : ViewOn V) (ok : Valid l p) (vs : List (VerdictOn V)) (a : Part V) (ha : a ∈ p.parts) (plain : ∀ v ∈ vs, v.plain) :
    let ts := (vs.foldl (work view) {l with saved := install l.saved p}).saved.mission.rows
    ∃ r ∈ ts, r.hole.id = a.id ∧ claim r = some a.statement := by
  have mem : child p a ∈ (install l.saved p).mission.rows :=
    ok.installed a ha
  apply (work_list (l := {l with saved := install l.saved p}) view vs (install_unique ok) plain).2.1 _ mem
  cases h : a.built <;> simp [child,claim,fill,h]

theorem agreesWithSplit (ok : Valid l p) (s : LifecycleState) (eq : l.saved.mission.rows.map Row.hole = s.holes)
    (same : ∀ a ∈ p.parts, a.resolver = p.parent.hole.resolver) :
    (install l.saved p).mission.rows.map Row.hole =
      (LifecycleProperties.splitHole s p.parent.hole.id (p.parts.map fun a => (child p a).hole)).holes := by
  unfold LifecycleProperties.splitHole
  rw [← eq]
  change (l.saved.mission.rows.flatMap (replace p)).map Row.hole = _
  rw [List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro r hr
  by_cases h : r.hole.id = p.parent.hole.id
  · have resolver : p.parent.hole.resolver = r.hole.resolver := by
      obtain ⟨parent,here,matchRow⟩ := ok.available.1
      have e := List.inj_on_of_nodup_map ok.unique hr here.1 (h.trans (parentFields _ _ _ matchRow).1.symm)
      subst r
      rcases matchRow with rfl|⟨_,_,_,_,_,_,_,sameParent⟩
      · rfl
      · rw [sameParent]; rfl
    simp only [replace, h, if_true, List.map_map]
    apply List.map_congr_left
    intro a ha
    simp [child, same a ha,resolver]
  · simp [replace, h, route]

theorem splitKeepsGoal (ok : accepts l p) (i : String)
    (old : i ∈ l.saved.mission.rows.map (·.hole.id) ∨ i ∈ l.saved.trail.flatMap mentioned) :
    (split l p).saved.mission.wantOf i = l.saved.mission.wantOf i := by
  rw [split,if_pos ok,restoreGoals]
  change goals p l.saved i = _
  unfold goals
  rw [List.find?_eq_none.mpr]
  · rfl
  intro a ha
  have fresh := (ok.1.parts a ha).2.1
  have usedId : i ∈ used l := List.mem_append_left _ (List.mem_append.mpr old)
  simp [show a.id ≠ i from fun e => fresh (e.symm ▸ usedId)]

/-- The completed parts remain in the restoreRows table. -/
theorem keepsGoals (ok : Valid l p) (old : DistinctGoals l.saved.mission) :
    DistinctGoals (install l.saved p).mission := by
  have casesFor (t : Row) (ht : t ∈ (install l.saved p).mission.rows) :
      (∃ r ∈ l.saved.mission.rows, r.hole.id ≠ p.parent.hole.id ∧ t = route p r) ∨ ∃ a ∈ p.parts, t = child p a := by
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp ht
    unfold replace at h
    split at h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact .inr ⟨a,ha,rfl⟩
    · rename_i other
      exact .inl ⟨r,hr,other,List.mem_singleton.mp h⟩
  have apart (a : Part V) (ha : a ∈ p.parts) (r : Row) (hr : r ∈ l.saved.mission.rows)
      (other : r.hole.id ≠ p.parent.hole.id) :=
    ((ok.parts a ha).2.2.2.2.2.2.2.1 r hr).resolve_right (fun h => other h.1)
  intro t ht st u hu su ne
  change goals p l.saved t.hole.id ≠ goals p l.saved u.hole.id
  rcases casesFor t ht with ⟨t,h,other,rfl⟩|⟨a,ha,rfl⟩ <;> rcases casesFor u hu with ⟨u,k,different,rfl⟩|⟨b,hb,rfl⟩
  all_goals simp only [route] at *
  · rw [unchanged ok _ h, unchanged ok _ k]
    exact old t h st u k su (fun e => ne (by rw [e]))
  · rw [unchanged ok _ h, show (child p b).hole.id = b.id from rfl, listed ok b hb]
    exact (apart b hb t h other).symm
  · rw [unchanged ok _ k, show (child p a).hole.id = a.id from rfl, listed ok a ha]
    exact apart a ha u k different
  · change goals p l.saved a.id ≠ goals p l.saved b.id
    rw [listed ok a ha, listed ok b hb]
    exact fun e => ne (congrArg (child p) (List.inj_on_of_nodup_map ok.distinct ha hb e))

theorem filled_iff (ok : Valid l p) (s : SavedOn V) :
    Filled (parentNow s p) ↔ complete s p := by
  have typed := ok.typed
  unfold parentNow
  cases h : p.parent.hole.typing <;> simp [Hole.fillClaim, h] at typed
  split <;> simp [Filled, fill, ok.scope, *]

theorem heldFacts {rule : Prop} (ok : Valid l p rule) (s : SavedOn V) (done : complete s p)
    (same : ∀ a ∈ p.parts, s.mission.wantOf a.id = a.goal) :
    l.saved.mission.wantOf p.parent.hole.id ⊆ (LifecycleFirstFit.facts s.mission).holds := by
  intro v hv
  obtain ⟨a, ha, want⟩ := ok.covers v hv
  obtain ⟨r, hr, id, _, hf⟩ := done a ha
  exact LifecycleFirstFit.factsHeld.mpr (sources s r hr hf (by rw [id, same a ha]; exact want))

theorem part_moves (ok : Valid l p) (lo : 0 < before p) (hi : before p < 1)
    (a : Part V) (ha : a ∈ p.parts) (o : HoleObservation) (h : a.feasibility = some o) :
    (o.value = .recordedMismatch → a.posterior < a.share) ∧
    (o.value = .passingWitness → a.share < a.posterior) := by
  have mem := List.mem_map_of_mem (f := Part.share) ha
  rw [ok.allocation] at mem
  obtain ⟨u,v⟩ := shares_inside lo hi (by have := ok.size; omega) _ mem
  have pos := mul_pos u (sub_pos.mpr v)
  simp only [Part.posterior,h,update,provisional,LifecycleTurn.Examples.instrument]
  constructor
  · intro e
    rw [if_neg (by rw [e]; decide),div_lt_iff₀ (by linarith)]
    nlinarith
  · intro e
    rw [if_pos e,lt_div_iff₀ (by linarith)]
    nlinarith

omit [Fintype V] [DecidableEq V] in
theorem growth (xs : List (Part V))
    (ok : ∀ a ∈ xs, 0 ≤ a.share ∧ a.share ≤ 1 ∧ ∃ o, a.feasibility = some o ∧ o.value = .passingWitness) :
    let b := (xs.map Part.share).prod
    let d := (xs.map Part.posterior).prod
    0 ≤ b ∧ b ≤ 1 ∧ b ≤ d ∧ (b < d ↔ 0 < b ∧ b < 1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨lo,hi,v,hv,yes⟩ := ok a (by simp)
    obtain ⟨l,h,le,iff⟩ := ih (fun t ht => ok t (by simp [ht]))
    have den : 0 < 1 + 8*a.share := by linarith
    have eq : a.posterior = 9*a.share / (1 + 8*a.share) := by
      simp only [Part.posterior, hv, yes, update, provisional,
        LifecycleTurn.Examples.instrument, if_true]
      rw [div_eq_div_iff (by linarith : 9/10 * a.share + (1 - 9/10) * (1 - a.share) ≠ 0) den.ne']
      ring
    have inc : a.share ≤ a.posterior := by
      rw [eq, le_div_iff₀ den]
      nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
    have strict : a.share < a.posterior ↔ 0 < a.share ∧ a.share < 1 := by
      rw [eq, lt_div_iff₀ den]
      constructor
      · intro t
        constructor <;> by_contra! bad <;> nlinarith
      · rintro ⟨u,w⟩
        nlinarith [mul_pos u (sub_pos.mpr w)]
    simp only [List.map_cons, List.prod_cons]
    refine ⟨mul_nonneg lo l, mul_le_one₀ hi l h, mul_le_mul inc le l (lo.trans inc), ?_⟩
    constructor
    · intro lt
      constructor
      · by_contra! bad
        rcases mul_eq_zero.mp (le_antisymm bad (mul_nonneg lo l)) with z|z
        · simp [eq,z] at lt
        · have e := le_antisymm le (le_of_not_gt (fun t => (iff.mp t).1.ne' z))
          rw [← e,z] at lt
          simp at lt
      · by_contra! bad
        have a1 : a.share = 1 := by nlinarith [mul_le_mul_of_nonneg_left h lo]
        have x1 : (xs.map Part.share).prod = 1 := by nlinarith [mul_le_mul_of_nonneg_right hi l]
        have e := le_antisymm le (le_of_not_gt (fun t => (iff.mp t).2.ne x1))
        rw [eq, a1, ← e, x1] at lt
        norm_num at lt
    · rintro ⟨pos,lt⟩
      have ap : 0 < a.share := by nlinarith
      have xp : 0 < (xs.map Part.share).prod := by nlinarith
      rcases hi.eq_or_lt with one|less
      · have xlt : (xs.map Part.share).prod < 1 := by simpa [one] using lt
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (iff.mpr ⟨xp,xlt⟩) ap)
          (mul_le_mul_of_nonneg_right inc (l.trans le))
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (strict.mpr ⟨ap,less⟩) xp)
        (mul_le_mul_of_nonneg_left le (lo.trans inc))

def readings (p : Proposal V) (v : ObservationValue) :=
  ∀ a ∈ p.parts, ∃ o, a.feasibility = some o ∧ o.value = v

theorem rise (ok : Valid l p) (yes : approved p) (pass : readings p .passingWitness) :
    before p < after p ↔ 0 < before p ∧ before p < 1 := by
  obtain ⟨_,ho,_⟩ := yes
  simp only [after, ho, Option.isSome_some, if_true]
  exact (growth p.parts fun a ha =>
    ⟨(ok.parts a ha).2.2.2.1,(ok.parts a ha).2.2.2.2.1,pass a ha⟩).2.2.2

theorem noRise (h : after p ≤ before p) :
    ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have bad : ¬ accepts l p := fun ok => h.not_gt ok.2.2
  exact ⟨bad,by simp [split,bad,Ledger.splits]⟩

theorem adequacyOnly (h : ∀ a ∈ p.parts, a.feasibility = none) :
    after p = before p ∧ ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have same : p.parts.map Part.posterior = p.parts.map Part.share := by
    apply List.map_congr_left
    intro a ha
    simp [Part.posterior,h a ha]
  have eq : after p = before p := by simp [after,same,before]
  exact ⟨eq,noRise eq.le⟩

theorem mismatch (a : Part V) (ha : a ∈ p.parts) (o : HoleObservation)
    (seen : a.feasibility = some o) (bad : o.value = .recordedMismatch) :
    ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := by
    rintro ⟨_,⟨_,_,_,_,votes⟩,_⟩
    obtain ⟨_,w,_,_,_,hw,_,_,_,pass⟩ := votes a ha
    cases seen.symm.trans hw
    exact (by decide : ObservationValue.recordedMismatch ≠ .passingWitness) (bad.symm.trans pass)
  exact ⟨refuse,by simp [split,refuse]⟩

theorem allMismatch (ok : Valid l p) (bad : readings p .recordedMismatch) :
    after p ≤ before p ∧ ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have le : (p.parts.map Part.posterior).prod ≤ before p := by
    unfold before
    have bounds : ∀ a ∈ p.parts, 0 ≤ a.posterior ∧ a.posterior ≤ a.share := by
      intro a ha
      obtain ⟨o,ho,hv⟩ := bad a ha
      have lo := (ok.parts a ha).2.2.2.1
      have hi := (ok.parts a ha).2.2.2.2.1
      have den : 0 < 9 - 8*a.share := by linarith
      have eq : a.posterior = a.share / (9 - 8*a.share) := by
        simp only [Part.posterior,ho,hv,update,provisional,LifecycleTurn.Examples.instrument,
          show ObservationValue.recordedMismatch ≠ .passingWitness by decide,if_false]
        rw [div_eq_div_iff (by linarith : (1 - 9/10) * a.share + (1 - (1 - 9/10)) * (1 - a.share) ≠ 0) den.ne']
        ring
      rw [eq]
      exact ⟨div_nonneg lo den.le,(div_le_iff₀ den).mpr (by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)])⟩
    exact List.prod_map_le_prod_map₀ _ _ (fun a ha => (bounds a ha).1) (fun a ha => (bounds a ha).2)
  have h : after p ≤ before p := by
    unfold after
    split
    · exact le
    · exact le_rfl
  exact ⟨h,noRise h⟩

theorem unjudged (h : p.review = none) : after p = before p ∧ ¬ accepts l p := by
  have eq : after p = before p := by simp [after,h]
  exact ⟨eq, fun ok => (ne_of_lt ok.2.2) eq.symm⟩

theorem selfJudged (o : TypingObservation) (h : p.review = some o) (self : o.evidence.judge = p.proposer) :
    ¬ accepts l p := by
  rintro ⟨_,⟨j,hj,_,⟨_,⟨_,author,_,ind,_⟩,_⟩,_⟩,_⟩
  cases h.symm.trans hj
  exact ind.1 (author.trans self.symm)

theorem reserved (ok : accepts l p) (h : p.parent.hole.resolver = .operator)
    (a : Part V) (ha : a ∈ p.parts) : (child p a).hole.resolver = .operator :=
  (ok.1.parts a ha).2.2.2.2.2.2.1 h

theorem rejected (bad : ¬ accepts l p) :
    (split l p).saved.mission = l.saved.mission ∧ (split l p).splits.length = l.splits.length + 1 := by
  simp [split,bad,Ledger.splits]

theorem citedSplit (ok : accepts l p) :
    ∃ q v, p.fit = some (q,v) ∧
      splitFit l p q v ∧
      q.judge ≠ p.proposer ∧
      ∃ review, p.review = some review ∧ review.pattern = some (q.patternId,q.patternHash) ∧
        ∃ e ∈ (split l p).splits, e.proposal = p ∧ e.accepted = true := by
  obtain ⟨q,v,fit,author,cited,_⟩ := ok.1.fitted
  obtain ⟨r,review,_,vote,_⟩ := ok.2.1
  obtain ⟨_,_,_,_,span⟩ := cited.one
  refine ⟨q,v,fit,cited,author ▸ span.2.2.1.2.2.2.2.2,r,review,?_,
    ⟨{l.saved with current := none},p,decide (accepts l p),if p.review.isSome then p.parts.map Part.posterior
      else p.parts.map Part.share,false⟩,?_,rfl,decide_eq_true ok⟩
  · rw [vote.2.2.2,patternName,fit]; rfl
  · rw [splitEntries]; exact List.mem_append_right _ (List.mem_singleton_self _)

theorem noFit (bad : p.fit = none) : ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := by
    intro ok
    obtain ⟨_,_,h,_⟩ := ok.1.fitted
    simp [bad] at h
  exact ⟨refuse,(rejected refuse).1⟩

theorem wrongRow (q : FittedPattern V) (v) (fit : p.fit = some (q,v))
    (bad : q.rowId ≠ p.parent.hole.id) : ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := by
    intro ok
    obtain ⟨_,_,h,_,cited,_⟩ := ok.1.fitted
    cases fit.symm.trans h
    obtain ⟨_,_,_,_,span⟩ := cited.one
    exact bad span.2.2.1.2.1.symm
  exact ⟨refuse,(rejected refuse).1⟩

theorem missingSource (q : FittedPattern V) (v) (fit : p.fit = some (q,v))
    (x : V) (hx : x ∈ q.square.ifHolds ∪ q.square.howeverHolds ∪ q.square.becauseHolds)
    (bad : sourceText l.saved p.parent p.text (p.source x) = none) :
    ¬ Fitted l p := by
  rintro ⟨_,_,h,_,cited,_⟩
  cases fit.symm.trans h
  obtain ⟨_,read,_⟩ := cited.2.1 x hx
  rw [bad] at read
  contradiction

theorem emptySource (q : FittedPattern V) (v) (fit : p.fit = some (q,v))
    (x : V) (hx : x ∈ q.square.ifHolds ∪ q.square.howeverHolds ∪ q.square.becauseHolds)
    (bad : sourceText l.saved p.parent p.text (p.source x) = some "") :
    ¬ Fitted l p := by
  rintro ⟨_,_,h,_,cited,_⟩
  cases fit.symm.trans h
  obtain ⟨text,read,span⟩ := cited.2.1 x hx
  rw [bad] at read
  cases read
  have limits := span.2.2.1.2.2.1 x hx
  exact Nat.not_lt_of_ge limits.2 (Nat.zero_le _ |>.trans_lt limits.1)

theorem outsideText (q : FittedPattern V) (v) (fit : p.fit = some (q,v))
    (x : V) (hx : x ∈ q.square.ifHolds ∪ q.square.howeverHolds ∪ q.square.becauseHolds)
    (bad : p.text.utf8ByteSize < (q.cite x hx).endByte) (source : p.source x = .mission := by rfl) :
    ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := by
    intro ok
    obtain ⟨_,_,h,_,cited,_⟩ := ok.1.fitted
    cases fit.symm.trans h
    obtain ⟨text,read,span⟩ := cited.2.1 x hx
    simp [source,sourceText] at read
    subst text
    exact bad.not_ge (span.2.2.1.2.2.1 x hx).2
  exact ⟨refuse,(rejected refuse).1⟩

theorem splitPart (ok : accepts l p) (a : Part V) (ha : a ∈ p.parts) :
    ∃ t ∈ (split l p).saved.mission.rows, t.hole = (child p a).hole ∧ t.scope = (child p a).scope ∧ t.belief = (child p a).belief := by
  rw [split,if_pos ok]
  exact restoreRow _ _ (ok.1.installed a ha)

theorem builtFacts (ok : accepts l p) (a : Part V) (ha : a ∈ p.parts)
    (q : HoleStatement) (o : HoleObservation) (built : a.built = some (q,o)) :
    let s := (split l p).saved
    Filled (child p a) ∧ (child p a).belief = some (update a.posterior .passingWitness) ∧
      ∃ t ∈ s.mission.rows, t.hole = (child p a).hole ∧ t.scope = (child p a).scope ∧ t.belief = (child p a).belief ∧
        ((∀ i ∈ t.needs.getD [], met s i) → a.goal ⊆ (LifecycleFirstFit.facts s.mission).holds) := by
  have pass := (ok.1.built a ha q o built).2.2.2.2.2.1
  have done : Filled (child p a) := by simp [Filled,child,built,fill]
  obtain ⟨t,mem,eq,sc,b⟩ := splitPart ok a ha
  refine ⟨done,by simp [child,built,pass],t,mem,eq,sc,b,fun ready v hv => ?_⟩
  apply released _ _ mem (by simpa [Filled,eq,sc] using done) ready
  rw [eq,split,if_pos ok,restoreGoals]
  change v ∈ goals p l.saved a.id
  rw [listed ok.1 a ha]
  exact hv

theorem builtIdle (ok : accepts l p) (a : Part V) (ha : a ∈ p.parts)
    (q : HoleStatement) (o : HoleObservation) (built : a.built = some (q,o)) (view : ViewOn V) :
    ∀ act ∈ actions view (split l p).saved, selected act ≠ some a.id := by
  have done := (builtFacts ok a ha q o built).1
  obtain ⟨t,mem,eq,sc,_⟩ := splitPart ok a ha
  have unique : UniqueIds (split l p).saved.mission.rows := by
    rw [split,if_pos ok]
    let t : SavedOn V := {install l.saved p with splits := l.splits ++ [⟨{l.saved with current := none},p,decide (accepts l p),
      if p.review.isSome then p.parts.map Part.posterior else p.parts.map Part.share,false⟩]}
    exact (restoreStable t (install_unique ok.1)).2.2
  have no := filledIdle view _ t mem unique (by simpa [Filled,eq,sc] using done)
  rw [eq] at no
  intro act h
  cases act <;> simp [selected] <;> rintro rfl
  · exact no.2.2.2 h
  · exact no.1 _ h
  · exact no.2.2.1 h
  · exact no.2.1 h
  · simp only [actions,menu,Finset.mem_insert,reduceCtorEq,false_or,List.mem_toFinset,List.mem_flatMap] at h
    obtain ⟨r,_,h⟩ := h
    unfold offer at h
    split_ifs at h <;> simp at h
  · simp only [actions,menu,Finset.mem_insert,reduceCtorEq,false_or,List.mem_toFinset,List.mem_flatMap] at h
    obtain ⟨r,_,h⟩ := h
    unfold offer at h
    split_ifs at h <;> simp at h

theorem openSibling (ok : accepts l p) (a : Part V) (ha : a ∈ p.parts) (openPart : a.built = none) :
    ∃ t ∈ (split l p).saved.mission.rows, t.hole.id = a.id ∧
      t.hole.typing = .typed a.statement ∧ t.belief = some a.posterior := by
  obtain ⟨t,mem,eq,_,b⟩ := splitPart ok a ha
  exact ⟨t,mem,by rw [eq]; rfl,by rw [eq]; simp [child,openPart],by rw [b]; simp [child,openPart]⟩

theorem badBuild (a : Part V) (ha : a ∈ p.parts) (q : HoleStatement) (o : HoleObservation)
    (built : a.built = some (q,o)) (bad : o.value = .recordedMismatch) :
    ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := fun ok =>
    (by decide : ObservationValue.recordedMismatch ≠ .passingWitness)
      (bad.symm.trans (ok.1.built a ha q o built).2.2.2.2.2.1)
  exact ⟨refuse,(rejected refuse).1⟩

theorem sameRevision (a : Part V) (ha : a ∈ p.parts) (q : HoleStatement) (o v : HoleObservation)
    (built : a.built = some (q,o)) (feasible : a.feasibility = some v)
    (same : v.artifactRevision = o.artifactRevision) :
    ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := fun ok =>
    (ok.1.built a ha q o built).2.2.2.2.2.2 v feasible same
  exact ⟨refuse,(rejected refuse).1⟩

/-- For the current lower click a fresh mission has no needs. Fits, typing
and filling retain that property; introducing needs requires a split. -/
theorem freeStep (view : ViewOn V) (s : SavedOn V) (a : Action) (v : VerdictOn V)
    (empty : s.splits = []) (free : ∀ t ∈ s.mission.rows, t.needs.getD [] = []) (ordinary : ¬ reviewMove a v) :
    ∀ t ∈ (apply view s a v).mission.rows, t.needs.getD [] = [] := by
  cases a <;> cases v <;> dsimp only [apply] <;> try exact free
  all_goals try exact (ordinary trivial).elim
  · split
    · exact free
    · rw [fitKeeps]; exact free
  · split <;> exact free
  · rename_i id k p q receipt d omitted words _
    split
    · rename_i h
      split
      · cases (typingRead d (omitted ∪ LifecycleClick.missing s id p)).1
        · intro t ht
          let b := LifecycleFirstFit.breadcrumb h.choose p (fun _ => q) receipt .adequate
          change t ∈ s.mission.rows.map (LifecycleFirstFit.replaceRow h.choose b) at ht
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
          by_cases eq : r.hole.id = h.choose.hole.id
          · rw [LifecycleFirstFit.replaceRow,if_pos eq]
            exact free h.choose h.choose_spec.1.listed
          · rw [LifecycleFirstFit.replaceRow,if_neg eq]
            exact free r hr
        · exact free
      · exact free
    · split <;> exact free
  · split
    · exact free
    split
    · exact free
    · rename_i o ids _ _ r find
      split
      · rename_i good
        split
        · rw [restoreEmpty _ (by exact empty)]
          intro t ht
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
          by_cases eq : u.hole.id = r.hole.id <;> simp [eq,free u hu,free r good.1.1.1]
        · intro t ht
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
          by_cases eq : u.hole.id = r.hole.id <;> simp [eq,free u hu,free r good.1.1.1]
      · exact free
  · split
    · exact free
    split
    · exact free
    · rename_i r find
      split
      · rename_i good
        intro t ht
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        by_cases eq : u.hole.id = r.hole.id <;> simp [eq,free u hu,free r good.1.1.1]
      · exact free

  · split <;> exact free

theorem freshNames (x : LifecycleStart.StartInput) (goal : Finset V)
    (steps : List (ViewOn V × Action × VerdictOn V)) (ordinary : ∀ z ∈ steps, ¬ reviewMove z.2.1 z.2.2) :
    let s := steps.foldl (fun s z => apply z.1 s z.2.1 z.2.2) (freshFor x goal)
    s.splits = [] ∧ namesPresent s := by
  have inv (s : SavedOn V) (empty : s.splits = []) (free : ∀ t ∈ s.mission.rows, t.needs.getD [] = [])
      (zs : List (ViewOn V × Action × VerdictOn V)) (plain : ∀ z ∈ zs, ¬ reviewMove z.2.1 z.2.2) :
      let u := zs.foldl (fun s z => apply z.1 s z.2.1 z.2.2) s
      u.splits = [] ∧ namesPresent u := by
    induction zs generalizing s with
    | nil => exact ⟨empty,fun r h i hi => (by simp [free r h] at hi)⟩
    | cons z zs ih =>
      rw [List.foldl_cons]
      have h := plain z List.mem_cons_self
      exact ih _ ((applySplits _ _ _ _ h).trans empty) (freeStep _ _ _ _ empty free h) (fun _ m => plain _ (List.mem_cons_of_mem _ m))
  exact inv _ rfl (by simp [LifecycleStart.start,LifecycleStart.row]) steps ordinary

theorem inherited (a : Part V) :
    (child p a).needs.getD [] = p.parent.needs.getD [] ++ a.needs := rfl

theorem routed (r : Row) (i : LifecycleHole.HoleId) :
    i ∈ (route p r).needs.getD [] ↔
      (i ∈ r.needs.getD [] ∧ i ≠ p.parent.hole.id) ∨
      (p.parent.hole.id ∈ r.needs.getD [] ∧ i ∈ p.parts.map Part.id) := by
  cases h : r.needs with
  | none => simp [route,h]
  | some ids =>
    simp [route,h]
    grind

theorem namesInstalled (ok : accepts l p) (old : namesPresent l.saved) :
    namesPresent (install l.saved p) := by
  have part (i : LifecycleHole.HoleId) (hi : i ∈ p.parts.map Part.id) :
      ∃ t ∈ (install l.saved p).mission.rows, t.hole.id = i := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact ⟨child p a,ok.1.installed a ha,rfl⟩
  have keep (r : Row) (hr : r ∈ l.saved.mission.rows) (i : LifecycleHole.HoleId) (hi : i ∈ r.needs.getD [])
      (ne : i ≠ p.parent.hole.id) :
      ∃ t ∈ (install l.saved p).mission.rows, t.hole.id = i := by
    obtain ⟨t,ht,eq⟩ := old r hr i hi
    exact ⟨route p t,List.mem_flatMap.mpr ⟨t,ht,by simp [replace,eq,ne]⟩,eq⟩
  intro t ht i hi
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ht
  unfold replace at h
  split at h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    rw [inherited,List.mem_append] at hi
    rcases hi with h|h
    · by_cases eq : i = p.parent.hole.id
      · exact (ok.1.parentNotSelf (eq ▸ h)).elim
      obtain ⟨r,hr,_,needs⟩ := ok.1.located
      exact keep r hr _ (by rw [needs]; exact h) eq
    · exact part i (ok.1.earlier a ha i h).1
  · rw [List.mem_singleton.mp h] at hi
    rcases (routed r i).mp hi with ⟨h,ne⟩|⟨_,h⟩
    · exact keep r hr i h ne
    · exact part i h

theorem dependent (s : SavedOn V) (r : Row) (h : r.needs.getD [] = [p.parent.hole.id]) :
    waits s (route p r) ↔ ¬ settled s (route p r) ∧
      ∃ a ∈ p.parts, ¬ met s a.id ∧ a.id ∉ assumed s (route p r) := by
  simp [waits,waitingNeed,routed,h]

theorem restoredNeeds (r : Row) (i : LifecycleHole.HoleId)
    (hi : i ∈ r.needs.getD []) (part : i ∈ p.parts.map Part.id) :
    p.parent.hole.id ∈ (back p r).needs.getD [] := by
  cases h : r.needs with
  | none => simp [h] at hi
  | some ids =>
    simp [h] at hi
    simp [back,h]
    obtain ⟨a,ha,e⟩ := List.mem_map.mp part
    exact ⟨i,hi,fun bad => (bad a ha e).elim⟩

theorem routedNames (s : SavedOn V) (p : Proposal V) (old : namesPresent s)
    (needs : ∀ i ∈ (parentNow s p).needs.getD [], ∃ r ∈ s.mission.rows, r.hole.id = i) :
    namesPresent (restoreRows s p) := by
  by_cases h : complete s p ∧ absent s p
  · have keep (i : String) (found : ∃ t ∈ s.mission.rows, t.hole.id = i) :
        ∃ t ∈ (restoreRows s p).mission.rows, t.hole.id = i := by
      obtain ⟨r,hr,id⟩ := found
      exact ⟨_,restoreMember s p r hr h,by rw [(joinedFields s p r).1,id]⟩
    intro r hr i hi
    rw [restoreRows,if_pos h] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · apply keep
      apply needs
      exact hi
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp hr
    unfold joined at hi
    split at hi
    · cases hn : r.needs with
      | none => simp [back,hn] at hi
      | some ns =>
        simp only [back,hn,Option.map_some,Option.getD_some,List.mem_eraseDups,List.mem_map] at hi
        obtain ⟨k,hk,rfl⟩ := hi
        split
        · exact ⟨parentNow s p,by simp [restoreRows,h],parentId s p⟩
        · exact keep _ (old r listed _ (by simp [hn,hk]))
    · exact keep _ (old r listed _ hi)
  · simpa [restoreRows,h] using old

theorem restoredNames (s : SavedOn V) (p : Proposal V) (old : namesPresent s)
    (needs : ∀ i ∈ p.parent.needs.getD [], ∃ r ∈ s.mission.rows, r.hole.id = i) :
    namesPresent (restoreRows s p) := by
  by_cases h : complete s p ∧ absent s p
  · have keep (i : String) (found : ∃ t ∈ s.mission.rows, t.hole.id = i) :
        ∃ t ∈ (restoreRows s p).mission.rows, t.hole.id = i := by
      obtain ⟨r,hr,id⟩ := found
      exact ⟨_,restoreMember s p r hr h,by rw [(joinedFields s p r).1,id]⟩
    intro r hr i hi
    rw [restoreRows,if_pos h] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · apply keep
      apply needs
      rw [parentNow,if_pos h.1,returnKnown] at hi
      swap
      · intro j hj
        apply needs
        unfold fill at hj
        split at hj <;> exact hj
      unfold fill at hi
      split at hi <;> exact hi
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp hr
    unfold joined at hi
    split at hi
    · cases hn : r.needs with
      | none => simp [back,hn] at hi
      | some ns =>
        simp only [back,hn,Option.map_some,Option.getD_some,List.mem_eraseDups,List.mem_map] at hi
        obtain ⟨k,hk,rfl⟩ := hi
        split
        · exact ⟨parentNow s p,by simp [restoreRows,h],parentId s p⟩
        · exact keep _ (old r listed _ (by simp [hn,hk]))
    · exact keep _ (old r listed _ hi)
  · simpa [restoreRows,h] using old

/-- The actual return is checked at its own position in the fold.
An older need may have been routed twice since it was saved. -/
def namesAlong (s : SavedOn V) : List (Entry V) → Prop
  | [] => True
  | e :: es =>
    let t := es.foldr (fun a z => if a.active then restoreRows z a.proposal else z) s
    namesAlong s es ∧ (e.active = true → ∀ i ∈ (parentNow t e.proposal).needs.getD [],
      ∃ r ∈ t.mission.rows, r.hole.id = i)

theorem namesFold (s : SavedOn V) (es : List (Entry V)) (old : namesPresent s)
    (needs : namesAlong s es) :
    namesPresent (es.foldr (fun a z => if a.active then restoreRows z a.proposal else z) s) := by
  induction es with
  | nil => exact old
  | cons e es ih =>
    rw [namesAlong] at needs
    rw [List.foldr_cons]
    split
    · exact routedNames _ _ (ih needs.1) (needs.2 (by assumption))
    · exact ih needs.1

theorem namesSplit (ok : accepts l p) (old : namesPresent l.saved)
    (needs : namesAlong {install l.saved p with splits := (split l p).splits} (split l p).splits) :
    namesPresent (split l p).saved := by
  rw [splitEntries] at needs
  rw [split,if_pos ok]
  exact namesFold _ _ (namesInstalled ok old) needs

theorem namesAfter (ok : accepts l p) (old : namesPresent l.saved)
    (needs : ∀ e ∈ (split l p).splits, e.active = true → ∀ i ∈ e.proposal.parent.needs.getD [],
      ∃ r ∈ (install l.saved p).mission.rows, r.hole.id = i) :
    namesPresent (split l p).saved := by
  rw [splitEntries] at needs
  rw [split,if_pos ok]
  let s : SavedOn V := {install l.saved p with splits := l.splits ++ [⟨{l.saved with current := none},p,decide (accepts l p),
       if p.review.isSome then p.parts.map Part.posterior else p.parts.map Part.share,false⟩]}
  have aux (es : List (Entry V)) (incl : es ⊆ s.splits) :
      let t := es.foldr (fun e t => if e.active then restoreRows t e.proposal else t) s
      namesPresent t ∧ ∀ r ∈ s.mission.rows, ∃ u ∈ t.mission.rows, u.hole.id = r.hole.id := by
    induction es with
    | nil => exact ⟨namesInstalled ok old,fun r h => ⟨r,h,rfl⟩⟩
    | cons e es ih =>
      dsimp only
      rw [List.foldr_cons]
      have prev := ih fun _ h => incl (List.mem_cons_of_mem _ h)
      split
      · rename_i yes
        refine ⟨restoredNames _ _ prev.1 ?_,?_⟩
        · intro i hi
          obtain ⟨r,hr,id⟩ := needs e (incl List.mem_cons_self) yes i hi
          obtain ⟨u,hu,eq⟩ := prev.2 r hr
          exact ⟨u,hu,eq.trans id⟩
        · intro r hr
          obtain ⟨u,hu,eq⟩ := prev.2 r hr
          unfold restoreRows
          split
          · exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hu),
              (congrArg Hole.id (joinedFields _ _ u).1).trans eq⟩
          · exact ⟨u,hu,eq⟩
      · exact prev
  exact (aux s.splits (List.Subset.refl _)).1

/-- The sole permitted collision is between a restoreRows parent and the
last part that needed an earlier part. Other rows keep the strict rule. -/
def inferencePair (s : SavedOn V) (p : Proposal V) (r t : Row) :=
  complete s p ∧ absent s p ∧ r = parentNow s p ∧
  ∃ a, p.parts.getLast? = some a ∧ a.needs ≠ [] ∧ a.id = t.hole.id ∧
    a.goal = s.mission.wantOf p.parent.hole.id

theorem restoredDistinct (s : SavedOn V) (p : Proposal V) (old : DistinctGoals s.mission)
    (diff : ∀ r ∈ s.mission.rows, r.scope = .inScope →
      s.mission.wantOf p.parent.hole.id = s.mission.wantOf r.hole.id →
      ∃ a, p.parts.getLast? = some a ∧ a.needs ≠ [] ∧ a.id = r.hole.id ∧
        a.goal = s.mission.wantOf p.parent.hole.id) :
    ∀ r ∈ (restoreRows s p).mission.rows, r.scope = .inScope →
    ∀ t ∈ (restoreRows s p).mission.rows, t.scope = .inScope → r ≠ t →
      (restoreRows s p).mission.wantOf r.hole.id ≠ (restoreRows s p).mission.wantOf t.hole.id ∨
      inferencePair s p r t ∨ inferencePair s p t r := by
  intro r hr sr t ht st ne
  rw [(restoredFields s p).1]
  by_cases h : complete s p ∧ absent s p
  · rw [restoreRows,if_pos h] at hr ht
    rcases List.mem_cons.mp hr with rfl|hr <;> rcases List.mem_cons.mp ht with rfl|ht
    · exact (ne rfl).elim
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      rw [parentId,(joinedFields s p u).1]
      by_cases eq : s.mission.wantOf p.parent.hole.id = s.mission.wantOf u.hole.id
      · right; left
        refine ⟨h.1,h.2,rfl,?_⟩
        rw [(joinedFields s p u).1]
        exact diff u hu (by simpa [(joinedFields s p u).2] using st) eq
      · exact .inl eq
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      rw [parentId,(joinedFields s p u).1]
      by_cases eq : s.mission.wantOf p.parent.hole.id = s.mission.wantOf u.hole.id
      · right; right
        refine ⟨h.1,h.2,rfl,?_⟩
        rw [(joinedFields s p u).1]
        exact diff u hu (by simpa [(joinedFields s p u).2] using sr) eq
      · exact .inl (Ne.symm eq)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      rw [(joinedFields s p u).1,(joinedFields s p v).1]
      exact .inl (old u hu (by simpa [(joinedFields s p u).2] using sr) v hv
        (by simpa [(joinedFields s p v).2] using st) (fun e => ne (congrArg (joined s p) e)))
  · rw [restoreRows,if_neg h] at hr ht
    exact .inl (old r hr sr t ht st ne)

theorem restoredStrict (s : SavedOn V) (p : Proposal V) (old : DistinctGoals s.mission)
    (diff : ∀ r ∈ s.mission.rows, r.scope = .inScope →
      s.mission.wantOf p.parent.hole.id ≠ s.mission.wantOf r.hole.id) :
    DistinctGoals (restoreRows s p).mission := by
  unfold restoreRows
  split
  · intro r hr sr u hu su ne
    rcases List.mem_cons.mp hr with rfl|hr <;> rcases List.mem_cons.mp hu with rfl|hu
    · exact (ne rfl).elim
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
      simpa [parentId,(joinedFields s p t).1] using diff t ht (by simpa [(joinedFields s p t).2] using su)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      simpa [parentId,(joinedFields s p t).1] using (diff t ht (by simpa [(joinedFields s p t).2] using sr)).symm
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rw [(joinedFields s p t).1,(joinedFields s p v).1]
      exact old t ht (by simpa [(joinedFields s p t).2] using sr) v hv
        (by simpa [(joinedFields s p v).2] using su) (fun e => ne (congrArg (joined s p) e))
  · exact old

/-- The equality on a part is licensed by Valid itself, not by a
general exception for completed rows. -/
theorem finalCollision (ok : Valid l p) (a : Part V) (ha : a ∈ p.parts)
    (eq : a.goal = l.saved.mission.wantOf p.parent.hole.id) :
    p.parts.getLast? = some a ∧ a.needs ≠ [] := by
  obtain ⟨r,hr,id,_⟩ := ok.located
  have allowed := (ok.parts a ha).2.2.2.2.2.2.2.1 r hr
  rw [id] at allowed
  exact (allowed.resolve_left (not_not.mpr eq)).2

theorem restoredDelivered (s : SavedOn V) (p : Proposal V)
    (parent : complete s p → settled (restoreRows s p) (parentNow s p))
    (done : delivered s = true) : delivered (restoreRows s p) = true := by
  by_cases h : complete s p ∧ absent s p
  · rw [delivered,List.all_eq_true]
    intro r hr
    rw [decide_eq_true_eq]
    intro sc
    rw [restoreRows,if_pos h] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact parent h.1
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp hr
    have old := of_decide_eq_true (List.all_eq_true.mp done r listed)
    simpa [h] using keptSettled s p r (old (by simpa [(joinedFields s p r).2] using sc))
  · simpa [restoreRows,h] using done

theorem restoredParent {rule : Prop} (ok : Valid l p rule) (s : SavedOn V) (same : ∀ a ∈ p.parts, s.mission.wantOf a.id = a.goal)
    (parent : s.mission.wantOf p.parent.hole.id = l.saved.mission.wantOf p.parent.hole.id)
    (done : complete s p) : settled (restoreRows s p) (parentNow s p) := by
  refine .inr ⟨?_,?_⟩
  · rw [(restoredFields s p).1,parentId,parent]
    have want := ok.fitted
    obtain ⟨q',v',_,_,fit,_,_⟩ := want
    obtain ⟨_,_,_,_,span⟩ := fit.one
    exact Finset.nonempty_of_ne_empty (fun e => span.2.2.2.2.1 (by simp [e]))
  · rw [(restoredFields s p).1,parentId,parent]
    exact (heldFacts ok s done same).trans (keptFacts s p)

open LifecyclePlanBoundary in
theorem noExtraCredit (s : SavedOn V) (p : Proposal V) (h : complete s p ∧ absent s p)
    (names : namesPresent s) (covered : s.mission.wantOf p.parent.hole.id ⊆ finish s)
    (r : Row) (cr : credited (restoreRows s p).mission r) :
    ∀ a ∈ s.mission.rows, joined s p a = r → credited s.mission a := by
  let q := fun b => ∀ a ∈ s.mission.rows, joined s p a = b → credited s.mission a
  apply cr q
  intro b filled supp a ha eq
  subst b
  apply creditRule
  · simpa [Filled,(joinedFields s p a).1,(joinedFields s p a).2] using filled
  have source (i : String) (hi : i ∈ (joined s p a).needs.getD []) (ne : i ≠ p.parent.hole.id) :
      ∃ b ∈ s.mission.rows, b.hole.id = i ∧
        (credited s.mission b ∨ (s.mission.wantOf i).Nonempty ∧ ∀ v ∈ s.mission.wantOf i,
          v ∈ s.mission.stated.holds ∨ ∃ u ∈ s.mission.rows, credited s.mission u ∧ v ∈ s.mission.wantOf u.hole.id) := by
    obtain ⟨b,hb,id,ok⟩ := supp i hi
    rw [restoreRows,if_pos h] at hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (ne (id.symm.trans (parentId s p))).elim
    obtain ⟨b,listed,rfl⟩ := List.mem_map.mp hb
    rw [(joinedFields s p b).1] at id
    refine ⟨b,listed,id,?_⟩
    rcases ok with c|⟨nonempty,all⟩
    · exact .inl (c b listed rfl)
    · rw [(restoredFields s p).1] at nonempty all
      refine .inr ⟨nonempty,fun v hv => ?_⟩
      rcases all v hv with st|⟨u,hu,cu,vu⟩
      · exact .inl (by simpa [restoreRows,h] using st)
      rw [restoreRows,if_pos h] at hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [parentId] at vu
        exact LifecycleFirstFit.factsHeld.mp (covered vu)
      obtain ⟨u,listedU,rfl⟩ := List.mem_map.mp hu
      exact .inr ⟨u,listedU,cu u listedU rfl,by simpa [(joinedFields s p u).1] using vu⟩
  intro i hi
  have ne : i ≠ p.parent.hole.id := by
    obtain ⟨r,hr,id⟩ := names a ha i hi
    exact fun e => h.2 r hr (id.trans e)
  by_cases part : i ∈ p.parts.map Part.id
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp part
    obtain ⟨r,hr,id,_,done⟩ := h.1 x hx
    refine ⟨r,hr,id,?_⟩
    rw [← id]
    rcases done with c|⟨ne,sub⟩
    · exact .inl c
    · exact .inr ⟨ne,fun v hv => LifecycleFirstFit.factsHeld.mp (sub hv)⟩
  apply source i _ ne
  unfold joined
  split
  · cases hn : a.needs with
    | none => simp [hn] at hi
    | some ns =>
      simp only [back,hn,Option.map_some,Option.getD_some,List.mem_eraseDups,List.mem_map]
      exact ⟨i,by simpa [hn] using hi,if_neg (by simpa using part)⟩
  · exact hi

theorem restoredFinish (s : SavedOn V) (p : Proposal V) (names : namesPresent s)
    (covered : complete s p → s.mission.wantOf p.parent.hole.id ⊆ finish s) :
    finish (restoreRows s p) = finish s := by
  apply Finset.Subset.antisymm _ (keptFacts s p)
  by_cases h : complete s p ∧ absent s p
  · intro v hv
    rcases LifecycleFirstFit.factsHeld.mp hv with st|⟨r,hr,c,w⟩
    · exact LifecycleFirstFit.factsHeld.mpr (.inl (by simpa [restoreRows,h] using st))
    rw [restoreRows,if_pos h] at hr
    rw [(restoredFields s p).1] at w
    rcases List.mem_cons.mp hr with rfl|hr
    · rw [parentId] at w
      exact covered h.1 w
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    rw [(joinedFields s p a).1] at w
    exact LifecycleFirstFit.factsHeld.mpr (.inr ⟨a,ha,noExtraCredit s p h names (covered h.1) _ c a ha rfl,w⟩)
  · simp [restoreRows,h]

theorem restoredAccepted (ok : Valid l p) (s : SavedOn V) (same : ∀ a ∈ p.parts, s.mission.wantOf a.id = a.goal)
    (parent : s.mission.wantOf p.parent.hole.id = l.saved.mission.wantOf p.parent.hole.id)
    (names : namesPresent s) :
    finish (restoreRows s p) = finish s ∧ (delivered s = true → delivered (restoreRows s p) = true) :=
  ⟨restoredFinish s p names (fun h => parent.symm ▸ heldFacts ok s h same),
    restoredDelivered s p (restoredParent ok s same parent)⟩

theorem restoredIdle (c : ViewOn V) (s : SavedOn V) (p : Proposal V)
    (done : delivered s = true)
    (parent : complete s p → settled (restoreRows s p) (parentNow s p)) :
    actions c (restoreRows s p) = {.stop} := by
  have deliveredNow := restoredDelivered s p parent done
  rw [delivered,List.all_eq_true] at deliveredNow
  have noWork : ∀ r ∈ (restoreRows s p).mission.rows, r.scope = .inScope → settled (restoreRows s p) r :=
    fun r hr => of_decide_eq_true (deliveredNow r hr)
  have idle : ∀ r ∈ (restoreRows s p).mission.rows,
      (if settled (restoreRows s p) r then [] else
        (if LifecycleHoleWork.CanWork (restoreRows s p).mission.rows r (.typeHole r.hole.id "") then
          offer c (restoreRows s p) r else []) ++
        (if canFill (restoreRows s p) r r.hole.id then [Action.attemptFill r.hole.id] else [])) = [] := by
    intro r hr
    split
    · rfl
    · rename_i h
      rw [if_neg (fun w => h (noWork r hr w.1.2)),if_neg (fun w => h (noWork r hr w.1.2))]
      rfl
  simp only [actions,menu]
  rw [List.flatMap_eq_nil_iff.mpr idle]
  simp

theorem needsParts (ok : Valid l p) (a : Part V) (ha : a ∈ p.parts) (i : LifecycleHole.HoleId) (hi : i ∈ a.needs) :
    i ∈ p.parts.map Part.id ∧ (p.parts.map Part.id).idxOf i < (p.parts.map Part.id).idxOf a.id :=
  ok.earlier a ha i hi

theorem noLater (a : Part V) (ha : a ∈ p.parts) (i : LifecycleHole.HoleId) (hi : i ∈ a.needs)
    (bad : i ∉ p.parts.map Part.id ∨ (p.parts.map Part.id).idxOf a.id ≤ (p.parts.map Part.id).idxOf i) :
    ¬ accepts l p ∧ (split l p).saved.mission = l.saved.mission := by
  have refuse : ¬ accepts l p := by
    intro ok
    obtain ⟨named,lt⟩ := needsParts ok.1 a ha i hi
    exact bad.elim (fun h => h named) (fun h => lt.not_ge h)
  exact ⟨refuse,(rejected refuse).1⟩

/-- Goals already used along this lineage. This is a proof device, not
another field of the save. An installed part is typed. Its ancestors'
goals cannot be used again on that branch. -/
def ancestralGoals (l : Ledger V) (id : String) : Finset (Finset V) :=
  ((l.splits.filter fun e => decide (ancestor l e.proposal.parent.hole.id id)).map
    fun e => e.original.mission.wantOf e.proposal.parent.hole.id).toFinset

theorem ancestorMem (l : Ledger V) (id : String) (g : Finset V) :
    g ∈ ancestralGoals l id ↔ ∃ e ∈ l.splits, ancestor l e.proposal.parent.hole.id id ∧
      e.original.mission.wantOf e.proposal.parent.hole.id = g := by
  simp [ancestralGoals,and_assoc]

/-- Read the limits from a refusal and the save at that move. Both can
hold. An ancestor test is on the entire goal, not on a shared fact. -/
def limitWords (s : SavedOn V) (entry : EntryOn V) : List String :=
  let explain (ps : List (Proposal V)) :=
    (if ∃ p ∈ ps, spareNames < (reservedNames s ∪ newNames s p).card then
      ["The mission has used its spare fact names. This draft needs more."] else []) ++
    (if ∃ p ∈ ps, ∃ a ∈ p.parts, a.goal ∈ ancestralGoals ⟨s⟩ p.parent.hole.id then
      ["One lemma split per result along a branch. A part repeats an ancestor's exact goal."] else [])
  match entry with
  | .rejected (.askSplit _) _ (.proposals ps) => explain ps
  | .rejected (.splitBy ..) _ (.review p) => explain [p]
  | _ => []

/-- Count drafts refused under the recorded batch reason. A mixed batch
is refused whole. Count each submitted draft once, not its later review. -/
def overLimitCount (s : SavedOn V) : ℕ :=
  (s.trail.map fun e => match e with
    | .rejected (.askSplit _) .tooManyNames (.proposals ds) => ds.length
    | _ => 0).sum

theorem noAncestorRepeat {l : Ledger V} {p : Proposal V} {rule : Prop} (ok : Valid l p rule) (a : Part V)
    (ha : a ∈ p.parts) : a.goal ∉ ancestralGoals l p.parent.hole.id := by
  intro h
  obtain ⟨e,he,path,eq⟩ := (ancestorMem _ _ _).mp h
  exact (ok.parts a ha).2.2.2.2.2.2.2.2 e he path eq.symm

theorem childAncestors {l : Ledger V} {p : Proposal V} {n : ℕ} (ok : accepts l p n)
    (a : Part V) (ha : a ∈ p.parts) :
    insert (l.saved.mission.wantOf p.parent.hole.id) (ancestralGoals l p.parent.hole.id) ⊆
      ancestralGoals (split l p n) a.id := by
  let t := split l p n
  let e : Entry V := ⟨{l.saved with current := none},p,decide (accepts l p n),
    if p.review.isSome then p.parts.map Part.posterior else p.parts.map Part.share,false⟩
  have ledger : t.splits = l.splits ++ [e] := splitEntries l p n
  have edge : ∃ b ∈ t.splits, b.active = true ∧ b.proposal.parent.hole.id = p.parent.hole.id ∧
      a.id ∈ b.proposal.parts.map Part.id :=
    ⟨e,by rw [ledger]; simp,by simp [e,ok],rfl,List.mem_map_of_mem ha⟩
  intro g hg
  rw [Finset.mem_insert] at hg
  apply (ancestorMem _ _ _).mpr
  rcases hg with rfl|prior
  · exact ⟨e,by rw [ledger]; simp,.single edge,rfl⟩
  · obtain ⟨b,hb,path,eq⟩ := (ancestorMem _ _ _).mp prior
    have old : ∀ {i j}, ancestor l i j → ancestor t i j := by
      intro i j path
      induction path with
      | single h =>
        obtain ⟨x,hx,rest⟩ := h
        exact .single ⟨x,by rw [ledger]; exact List.mem_append_left _ hx,rest⟩
      | tail _ h ih =>
        obtain ⟨x,hx,rest⟩ := h
        exact .tail ih ⟨x,by rw [ledger]; exact List.mem_append_left _ hx,rest⟩
    exact ⟨b,by rw [ledger]; exact List.mem_append_left _ hb,.tail (old path) edge,eq⟩

/-- A fresh goal can be repeated once by the final step. At a repeated
goal the next part must be fresh. Charge two positions per still unused
goal and one extra position for a current goal already in the ancestry. -/
def positions (l : Ledger V) (id : String) :=
  2 * (Fintype.card (Finset V) - (ancestralGoals l id).card) +
    if l.saved.mission.wantOf id ∈ ancestralGoals l id then 1 else 0

def branchBudget (l : Ledger V) (id : String) :=
  (Fintype.card (Finset V) + 1) ^ positions l id

theorem positionsDrop {l : Ledger V} {p : Proposal V} {n : ℕ} (ok : accepts l p n)
    (a : Part V) (ha : a ∈ p.parts) :
    positions (split l p n) a.id < positions l p.parent.hole.id := by
  let g := l.saved.mission.wantOf p.parent.hole.id
  let old := ancestralGoals l p.parent.hole.id
  let next := ancestralGoals (split l p n) a.id
  have sub : insert g old ⊆ next := childAncestors ok a ha
  have count := Finset.card_le_card sub
  have max := Finset.card_le_univ next
  have goal : (split l p n).saved.mission.wantOf a.id = a.goal := by
    rw [split,if_pos ok,restoreGoals]
    exact listed ok.1 a ha
  unfold positions
  rw [goal]
  change 2 * (_ - next.card) + (if a.goal ∈ next then 1 else 0) <
    2 * (_ - old.card) + (if g ∈ old then 1 else 0)
  by_cases repeatGoal : g ∈ old
  · rw [if_pos repeatGoal]
    rw [Finset.insert_eq_of_mem repeatGoal] at sub count
    by_cases more : old.card < next.card
    · split <;> omega
    · have eq := Finset.eq_of_subset_of_card_le sub (not_lt.mp more)
      rw [← eq,if_neg (noAncestorRepeat ok.1 a ha)]
      omega
  · rw [if_neg repeatGoal]
    rw [Finset.card_insert_of_notMem repeatGoal] at count
    split <;> omega

/-- Each accepted split consumes one branch and leaves less capacity
in all its children together. The base exceeds the largest number of
distinct part goals. This is a proof bound, not a run setting. -/
theorem splitSpends {l : Ledger V} {p : Proposal V} {n : ℕ} (ok : accepts l p n) :
    (p.parts.map fun a => branchBudget (split l p n) a.id).sum < branchBudget l p.parent.hole.id := by
  let k := Fintype.card (Finset V)
  let d := positions l p.parent.hole.id
  have size : p.parts.length ≤ k := by
    have h := Finset.card_le_univ (p.parts.map Part.goal).toFinset
    rw [List.toFinset_card_of_nodup ok.1.distinct,List.length_map] at h
    exact h
  have positive : 0 < d := by
    obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp (show 0 < p.parts.length from by have := ok.1.size; omega)
    exact (Nat.zero_le _).trans_lt (positionsDrop ok a ha)
  let w := (k+1) ^ (d-1)
  have children : (p.parts.map fun a => branchBudget (split l p n) a.id).sum ≤
      (p.parts.map fun _ => w).sum := by
    apply List.sum_le_sum
    intro a ha
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.le_sub_one_of_lt (positionsDrop ok a ha)
  have amount : (p.parts.map fun _ => w).sum = p.parts.length * w := by
    induction p.parts with
    | nil => simp
    | cons a xs _ => simp [add_mul,add_comm]
  rw [amount] at children
  have pos : 0 < w := Nat.pow_pos (by omega)
  change _ < (k+1) ^ d
  rw [show d = (d-1)+1 by omega,Nat.pow_succ,mul_comm]
  exact children.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) pos)

/-- A fresh row has one possible typing before its split capacity.
Installed parts have no such extra typing. Count steps that spend
either opportunity. The sum over all active branches can only shrink
as other rows finish. The premises identify the branch replaced at
each step and the remaining list after that step. -/
theorem spentBound (n : ℕ) (rows : ℕ → List ℕ)
    (steps : ∀ i < n, ∃ other children : List ℕ, ∃ parent : ℕ,
      (rows i).sum = other.sum + parent ∧
      (rows (i+1)).sum ≤ other.sum + children.sum ∧
      (children.sum + 1 = parent ∨
        ∃ (l : Ledger V) (p : Proposal V), accepts l p ∧
          parent = branchBudget l p.parent.hole.id ∧
          children = p.parts.map fun a => branchBudget (split l p) a.id)) :
    n + (rows n).sum ≤ (rows 0).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => steps i (by omega))
    obtain ⟨other,children,parent,h,b,work⟩ := steps n (by omega)
    have lt : children.sum < parent := by
      rcases work with eq | ⟨l,p,ok,rfl,rfl⟩
      · omega
      · exact splitSpends ok
    omega

theorem restoreReadout (s : SavedOn V) : (LifecycleSplit.restoreCompleted s).current = s.current := by
  have preserve (es : List (LifecycleClick.SplitEntry V)) :
      (es.foldr (fun e t => if e.active then LifecycleSplit.restoreRows t e.proposal else t) s).current = s.current := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold LifecycleSplit.restoreRows
        split <;> exact ih
      · exact ih
  exact preserve _

theorem splitReadout (l : Ledger V) (p : Proposal V) :
    (split l p).saved.current = l.saved.current := by
  unfold split
  dsimp only
  split
  · rw [restoreReadout]
    rfl
  · rfl

theorem fillReadout (c : ViewOn V) (s : SavedOn V) (i q : String)
    (o : HoleObservation) (ids : List String) (review : Option FillReview) :
    (apply c s (.attemptFill i) (.fill q o ids review)).current = s.current := by
  simp only [apply]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  · rw [restoreReadout]
    rfl
  · rfl

attribute [local simp] prior

namespace Example

open LifecycleFirstStep (typeG stopG)
def base := fresh LifecycleStart.Example.single true
def whole : Row :=
  let r := LifecycleStart.row LifecycleStart.Example.single
  {r with hole := {r.hole with typing := .typed "Show both facts"}, belief := some (1/100)}
def initial : Ledger Bool :=
  ⟨{base with mission := {base.mission with rows := [whole], wantOf := fun _ => Finset.univ}}⟩
def ballot (i q : String) (d : TypingVerdict := .adequate) : TypingObservation :=
  ⟨q,d,{evidence d.asObservationValue with holeId := i},none⟩

def reading (i : String) (v : ObservationValue := .passingWitness) :=
  some {evidence v with holeId := i}

def a : Part Bool := ⟨"A","Show true",.agent "agent",{true},1/10,some (ballot "A" "Show true"),reading "A",none,[]⟩
def b : Part Bool := ⟨"B","Show false",.agent "agent",{false},1/10,some (ballot "B" "Show false"),reading "B",none,[]⟩
def pattern (r : Row) (x : V) (goal : Finset V) : FittedPattern V where
  patternId := "split"
  patternHash := "split-v1"
  reading := r.hole.place.reading
  rowId := r.hole.id
  square := ⟨{x},{x},{x},goal,∅,1,zero_le_one,le_rfl⟩
  cite _ _ := ⟨0,4⟩
  fitter := "author"
  judge := "judge"
  tension _ i w := i = {x} ∧ w = {x}
  ground _ _ _ g := g = {x}
  result _ _ _ _ y := y = goal

def reviewed (r : Row) (x : V) (goal : Finset V) (text : String) :=
  LifecycleFirstFit.proposal (pattern r x goal) (fun _ => text) "review" .adequate

theorem exampleFit (l : Ledger V) (p : Proposal V) (x : V) (goal : Finset V)
    (fit : p.fit = some (pattern p.parent x goal,.fits))
    (author : p.proposer = "author") (text : p.text = "Both")
    (scope : p.parent.scope = .inScope) (openRow : ¬ Filled p.parent)
    (outstanding : ¬ l.saved.mission.wantOf p.parent.hole.id ⊆ (LifecycleFirstFit.facts l.saved.mission).holds)
    (covers : ∀ v ∈ goal, ∃ a ∈ p.parts, v ∈ a.goal)
    (want : l.saved.mission.wantOf p.parent.hole.id = goal)
    (source : p.source = fun _ => .mission := by rfl)
    (ok : writtenBy (pattern p.parent x goal).patternHash (pattern p.parent x goal).judge l.saved.trail = false := by rfl) : Fitted l p := by
  refine ⟨_,_,fit,author.symm,⟨by simp [pattern],?_,ok⟩,covers,?_⟩
  · intro i hi
    refine ⟨p.text,by simp [source,sourceText],scope,openRow,⟨rfl,rfl,?_,by simp [pattern],by simp [pattern],by simp [pattern]⟩,
      rfl,outstanding,⟨⟨x,by simp [pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
    intro _ _
    rw [text]
    simp [pattern]; decide
  · intro v hv _
    exact want ▸ hv

def plan : Proposal Bool :=
  let text := "Together the two facts exhaust Bool"
  ⟨whole,"author",text,some (reviewed whole true Finset.univ text),[a,b],
    "Both",some (pattern whole true Finset.univ,.fits),fun _ => .mission,"",[],""⟩
@[local simp] theorem wholeNeeds : whole.needs = some [] := rfl
@[local simp] theorem planNeeds : plan.parent.needs = some [] := rfl
def openParts := (split initial plan).saved

@[local simp] private theorem openCurrent : openParts.current = none := by
  rw [openParts,splitReadout]
  rfl

theorem halfShares : shares (1/2) 2 = [3/4,2/3] := by
  have no : ¬ ∃ q : ℚ, 0 ≤ q ∧ q ^ 2 = 1/2 := by
    rintro ⟨q,h,e⟩
    apply irrational_sqrt_two
    refine ⟨2*q,?_⟩
    have eq : (q:ℝ)^2 = 1/2 := by simpa using congrArg (fun z : ℚ => (z:ℝ)) e
    push_cast
    rw [← Real.sqrt_sq (show 0 ≤ 2*(q:ℝ) by positivity)]
    congr 1
    nlinarith
  rw [shares,if_neg (by decide),dif_neg no,if_neg (by norm_num)]
  norm_num [ratios,cut]

namespace Refusal
open LifecycleClick.OmissionExample
def input := LifecycleStart.Example.single
def view := oneView input true
def narrowPattern := patternOn input true
def words := "This omits the second fact."
def fitted := click view (startTwo input) (.fit [(narrowPattern,"One fact",.fits)])
def saved := apply view fitted (.typeHole "initial" (key narrowPattern)) (.typing narrowPattern "One fact" "receipt" .inadequate {false} words)
def log : Ledger Bool := ⟨saved⟩
def parent := LifecycleStart.row input
def q := {pattern parent true Finset.univ with cite := fun _ _ => ⟨15,21⟩}
def proposal : Proposal Bool :=
  {plan with parent := parent, text := view.text, fit := some (q,.fits), source := fun _ => .words 1}

theorem savedWords : saved.trail = [.fitted (note narrowPattern "One fact") .fits (some {false}),
    .typing (LifecycleFirstFit.breadcrumb parent narrowPattern (fun _ => "One fact") "receipt" .inadequate)
      {false} .inadequate {false} {true} words] :=
  (narrowTyping input "One fact" "receipt" words).1

theorem onWords : Fitted log proposal := by
  refine ⟨q,.fits,rfl,rfl,⟨by simp [q,pattern],?_,by simp [log,savedWords]⟩,?_,?_⟩
  · intro i hi
    refine ⟨words,?_,rfl,by simp [proposal,parent,LifecycleStart.row,Filled],
      ⟨rfl,rfl,?_,by simp [q,pattern],by simp [q,pattern],by simp [q,pattern]⟩,
      rfl,?_,⟨⟨true,by simp [q,pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
    · simp [log,proposal,sourceText,refusalText,savedWords,leavesOut,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,narrowPattern,patternOn,LifecycleStart.row]
    · intro _ _; exact (by decide : 15 < 21 ∧ 21 ≤ words.utf8ByteSize)
    · have eq : saved.mission = (startTwo input).mission :=
        (narrowTyping input "One fact" "receipt" words).2.2.2.2.2.2.2.2.2
      change ¬ saved.mission.wantOf parent.hole.id ⊆ (LifecycleFirstFit.facts saved.mission).holds
      rw [eq]
      simp [startTwo,fresh,LifecycleStart.start,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  · intro i _
    cases i
    · exact ⟨b,by simp [proposal,plan],by simp [b]⟩
    · exact ⟨a,by simp [proposal,plan],by simp [a]⟩
  · intro i _ _
    simp [q,pattern]

theorem onMission : ¬ Fitted log {proposal with source := fun _ => .mission} := by
  rintro ⟨f,v,h,_,cited,_⟩
  cases h.symm.trans (show proposal.fit = some (q,.fits) from rfl)
  obtain ⟨text,read,fit⟩ := cited.2.1 true (by simp [q,pattern])
  simp [sourceText] at read
  subst text
  exact (by decide : view.text.utf8ByteSize < 21).not_ge (fit.2.2.1.2.2.1 true (by simp [q,pattern])).2

def other := {parent with hole := {parent.hole with id := "other"}}
def wrong := {proposal with parent := other, fit := some ({q with rowId := "other"},.fits)}
theorem otherRow : ¬ Fitted log wrong := by
  apply missingSource _ _ rfl true (by simp [q,pattern])
  simp [log,wrong,proposal,sourceText,refusalText,savedWords,other,parent,LifecycleStart.row,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor]

theorem oldWords : ¬ Fitted ⟨apply view fitted (.typeHole "initial" (key narrowPattern)) (.typing narrowPattern "One fact" "receipt" .inadequate {false})⟩ proposal := by
  apply emptySource _ _ rfl true (by simp [q,pattern])
  have h := (narrowTyping input "One fact" "receipt").1
  simp only [proposal,sourceText,refusalText,show (apply view fitted (.typeHole "initial" (key narrowPattern)) (.typing narrowPattern "One fact" "receipt" .inadequate {false})).trail = _ from h]
  simp [leavesOut,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,patternOn,LifecycleStart.row]
def conditions : JudgedList Bool :=
  ⟨input.text.contentHash,"lister","reviewer","list receipt",
    [⟨"Name",⟨0,4⟩,false,true⟩,⟨"required.",⟨5,14⟩,false,false⟩]⟩
def listedStart := resumeOn input true none (some conditions)
theorem narrowComparison : missing listedStart "initial" narrowPattern = {false} := by
  have empty : finish listedStart = ∅ := by
    ext z
    simp [finish,LifecycleFirstFit.factsHeld,listedStart,resumeOn,conditions,JudgedList.issue,
      JudgedList.goals,LifecycleStart.start,LifecycleStart.row,LifecycleHoleContext.Filled]
  rw [missing,empty]
  exact (show (SDiff.sdiff (SDiff.sdiff ({true,false} : Finset Bool) ∅) {true}) = {false} from by decide)

theorem listedParent : availableParent listedStart (fromList parent conditions) ∧
    (fromList parent conditions).belief = some (prior listedStart (.attemptFill parent.hole.id)) := by
  have ok : conditions.issue input.text.contentHash = none := by
    simp [conditions,JudgedList.issue,JudgedList.goals]
  have atStart : listedStart = {freshFor input conditions.goals with trail := [.conditions conditions]} := by
    simp [listedStart,resumeOn,ok]
  rw [atStart]
  refine ⟨⟨⟨parent,⟨by simp [LifecycleStart.start,parent],rfl⟩,.inr
    ⟨rfl,conditions,?_,ok,?_,parent.hole.place.reading,rfl,rfl⟩⟩,?_⟩,?_⟩
  · simp [parentStatement,parent,LifecycleStart.row,conditions]
  · simp [parent]
  · simp [namesPresent,LifecycleStart.start,LifecycleStart.row]
  · simp [fromList,prior,LifecycleStart.start,parent,LifecycleStart.row]

def onList := apply view listedStart (.fitRow "initial") (.fit [(narrowPattern,"One fact",.fits)])
def refusedOnList := apply view onList (.typeHole parent.hole.id (key narrowPattern))
  (.typing narrowPattern "One fact" "receipt" .inadequate {false} words)

theorem refusalOnList :
    refusedOnList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false}),
      .typing (LifecycleFirstFit.breadcrumb parent narrowPattern (fun _ => "One fact") "receipt" .inadequate)
        {false} .inadequate {false} {true} words] ∧
    refusedOnList.mission = (freshFor input conditions.goals).mission ∧
    canAsk view refusedOnList parent := by
  have ok : conditions.issue input.text.contentHash = none := by
    simp [conditions,JudgedList.issue,JudgedList.goals]
  have base : listedStart = {freshFor input conditions.goals with trail := [.conditions conditions]} := by
    simp [listedStart,resumeOn,ok]
  have named : askable view listedStart "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,listedStart,resumeOn,ok,
      answered,refused]
  have first : onList = {listedStart with trail := [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false})]} := by
    rw [onList]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩,narrowComparison]
    simp [listedStart,resumeOn,ok]
  have held : heldFit view onList "initial" narrowPattern "One fact" := by
    rw [first]
    exact ⟨named.1,⟨narrowPattern.judge,.fits,some {false},by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have fit : LifecycleFirstFit.EligibleIndex view.text onList.mission (judgments onList.trail)
      (single narrowPattern) (only narrowPattern) parent := by
    rw [first]
    have e := oneEligible input true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [base,conditions,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,Filled,Finset.subset_iff]
    · simp [base,conditions,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,Filled,Finset.subset_iff,single,only,
        narrowPattern,patternOn]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have covers : ({false} : Finset Bool) ⊆ onList.mission.wantOf parent.hole.id := by
    simp [first,base,conditions,JudgedList.goals,parent]
  rw [refusedOnList,applyTypingWith view "One fact" "receipt" .inadequate {false} (r := parent) held fit words,if_pos covers]
  simp only [LifecycleFirstFit.write,typingRead,show TypingVerdict.inadequate ≠ .adequate by decide]
  rw [first]
  refine ⟨?_,?_,?_⟩
  · simp [base,missing,partFacts,finish,contextOf,conditions,JudgedList.goals,parent,LifecycleStart.row,LifecycleStart.start,narrowPattern,patternOn,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled]
    exact ⟨rfl,by decide⟩
  · simp [base]
  simp [canAsk,listedAsk,workerReady,canFill,LifecycleHoleWork.CanWork,Available,parentStatement,base,
    conditions,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,Filled,Finset.subset_iff,narrow,leavesOut,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    single,only,missing,partFacts,narrowPattern,patternOn,oneView,view,finish,contextOf,JudgedList.issue,Finset.disjoint_left]

theorem askOnList : canAsk view refusedOnList parent := refusalOnList.2.2

theorem missingList : maySplit view saved parent ∧ ¬ canAsk view saved parent := by
  refine ⟨(narrowTyping input "One fact" "receipt" words).2.2.1, noList _ _ _ ?_ (by simp [workerReady,canFill,parent,LifecycleStart.row])⟩
  rw [parentStatement,savedWords]
  rfl

def splitDraft : Draft Bool := ⟨q,{sampleParts with thenText := "the two facts"},"writer"⟩

theorem needsLibrary : ¬ listedSplit view proposal ∧
    listedSplit {view with entries := splitDraft.listing :: view.entries} proposal := by
  refine ⟨unlisted rfl ?_,rfl,q,.fits,rfl,⟨rfl,rfl,List.mem_cons_self⟩,rfl⟩
  simp [view,oneView,keys,key,q,pattern,patternOn]

def offeredDraft := {proposal with
  parent := fromList parent conditions
  name := "two facts"
  review := none
  parts := [{a with share := 3/4, vote := none, feasibility := none},
            {b with share := 2/3, vote := none, feasibility := none}]
  source := fun _ => .words 2}

def writtenView : ViewOn Bool := {view with entries := splitDraft.listing :: view.entries}

theorem draftFits : draftBatch writtenView refusedOnList parent [offeredDraft] := by
  have noRecord : refusedOnList.splits = [] := by
    rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  have base := refusalOnList.2.1
  have ask : canAsk writtenView refusedOnList parent := by
    have old := askOnList.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])
    have keep : narrow writtenView refusedOnList parent ≠ [] := by
      simp [narrow,refusalOnList.1,refusalOnList.2.1,conditions,JudgedList.goals,
        parent,LifecycleStart.row,LifecycleStart.start,narrowPattern,patternOn,view,writtenView,oneView,leavesOut,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,finish,contextOf,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,Finset.disjoint_left]
    exact .inl ⟨⟨old.1.1,old.1.2.1,old.1.2.2.1,old.1.2.2.2.1,.inl keep⟩,old.2⟩
  refine ⟨⟨ask,by simp [pending,refusalOnList.1],by simp [needsWrite,refusalOnList.1]⟩,by simp,by simp,by simp [offeredDraft,a,b],?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  refine ⟨by decide,rfl,by simp [unreviewed,offeredDraft,proposal,plan],by simp [reviewedName,noRecord,refusalOnList.1],
    ⟨rfl,q,.fits,rfl,⟨rfl,rfl,List.mem_cons_self⟩,rfl⟩,?_⟩
  refine ⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : refusedOnList.mission = listedStart.mission := by
      have ok : conditions.issue input.text.contentHash = none := by
        simp [conditions,JudgedList.issue,JudgedList.goals]
      rw [base]
      simp [listedStart,resumeOn,ok]
    refine ⟨⟨parent,(askOnList.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])).2.1.1,.inr ⟨rfl,conditions,?_,?_,?_,parent.hole.place.reading,rfl,rfl⟩⟩,?_⟩
    · simp [parentStatement,refusalOnList.1,parent,LifecycleStart.row,conditions]
    · simp [conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.row]
    · rw [eq]
      simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.row]
    · simp [namesPresent,eq,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,LifecycleStart.row]
  · norm_num [offeredDraft,fromList,before,a,b,parent,LifecycleStart.row,provisional]
  · simp [base,LifecycleStart.start]
  · simp [offeredDraft,a,b,used,refusalOnList.1,base,Ledger.splits,noRecord,fromList,note,citation,LifecycleStart.start,parent,LifecycleStart.row,
      conditions,JudgedList.goals,mentioned,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,narrowPattern,patternOn]
    norm_num
    decide
  · intro v _
    cases v <;> simp [offeredDraft,a,b]
  · rw [show before offeredDraft = 1/2 by norm_num [before,offeredDraft,a,b],
      show offeredDraft.parts.length = 2 from rfl,halfShares]
    rfl
  · refine ⟨q,.fits,rfl,rfl,⟨by simp [q,pattern],?_,by simp [refusalOnList.1]⟩,?_,?_⟩
    · intro i hi
      refine ⟨words,?_,rfl,by simp [offeredDraft,fromList,Filled],
        ⟨rfl,rfl,?_,by simp [q,pattern],by simp [q,pattern],by simp [q,pattern]⟩,
        rfl,?_,⟨⟨true,by simp [q,pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · simp [offeredDraft,fromList,sourceText,refusalText,refusalOnList.1,leavesOut,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
          parent,narrowPattern,patternOn,LifecycleStart.row]
      · intro _ _; exact (by decide : 15 < 21 ∧ 21 ≤ words.utf8ByteSize)
      · simp [base,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleStart.start,conditions,
          JudgedList.goals,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    · intro i _
      cases i <;> simp [offeredDraft,a,b]
    · intro i _ _
      simp [q,pattern]
  · simp [offeredDraft,BuiltOK,a,b]
  · simp [offeredDraft,fromList,parent,LifecycleStart.row]
  · simp [offeredDraft,a,b]
  · apply noSpare
    · simp [reservedNames,noRecord]
    · simp [rowFacts,base,offeredDraft,a,b,LifecycleStart.start,parent,LifecycleStart.row,conditions,JudgedList.goals]

def proposedOnList : SavedOn Bool := {refusedOnList with
  trail := refusedOnList.trail ++ [.proposals "initial" view.textHash [offeredDraft]]}

theorem oneDraft :
    pending writtenView proposedOnList "initial" = [offeredDraft] ∧
    ¬ askNow writtenView proposedOnList parent := ⟨pendingAfter draftFits,noSecondAsk draftFits⟩

theorem failedDraft : ¬ unreviewed {offeredDraft with failures := "judged"} := by
  simp [unreviewed]

def newBelief : SavedOn Bool :=
  {proposedOnList with mission := {proposedOnList.mission with
    rows := [{parent with belief := some (1/10)}]}}

theorem staleDraft :
    EntryOn.proposals "initial" view.textHash [offeredDraft] ∈ newBelief.trail ∧
    pending writtenView newBelief "initial" = [] := by
  simp [pending,sharesMatch,newBelief,proposedOnList,refusalOnList.1,offeredDraft,
    before,a,b,parent,fromList,LifecycleStart.row,writtenView]
  norm_num

end Refusal

theorem acceptedPlan : accepts initial plan := by
  refine ⟨⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact typedParent _ _ ⟨by simp [initial,plan],rfl⟩ (by simp [namesPresent,initial,whole,LifecycleStart.row])
  · norm_num [whole,before,plan,a,b]
  · simp [initial]
  · simp [plan,a,b,used,initial,whole,LifecycleStart.row,LifecycleStart.Example.single,base,fresh]
    norm_num
    decide
  · intro v _
    cases v
    · exact ⟨b,by simp [plan],by simp [b]⟩
    · exact ⟨a,by simp [plan],by simp [a]⟩
  · rw [show before plan = (1/10:ℚ)^2 by norm_num [before,plan,a,b],
      show plan.parts.length = 2 from rfl,shares_equal (1/10) (by norm_num) 2 (by decide)]
    rfl
  · refine exampleFit _ _ true Finset.univ rfl rfl rfl rfl (by simp [plan,whole,Filled]) ?_ ?_ rfl
    · simp [initial,plan,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,whole,Filled,base,fresh]
    · intro v _
      cases v <;> simp [plan,a,b]
  · simp [plan,a,b,BuiltOK]
  · simp [plan,whole,LifecycleStart.row]
  · simp [plan,a,b]
  · apply noSpare
    · simp [reservedNames,initial,base,fresh]
    · simp [rowFacts,initial,plan,a,b,base,fresh]
  · simp [approved,reviewed,patternName,pattern,LifecycleFirstFit.proposal,plan,whole,LifecycleStart.row, LifecycleStart.Example.single,a,b,ballot,reading,
      voteOK,observedBy,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,plan,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

def votesOnly := {plan with parts := [{a with feasibility := none},{b with feasibility := none}]}
def mixedPlan := {plan with parts := [a,{b with feasibility := reading "B" .recordedMismatch}]}

theorem controls :
    (split initial {plan with review := none}).saved.mission = initial.saved.mission ∧
    (split initial {plan with review := some (ballot "initial" plan.assembly .inadequate)}).saved.mission = initial.saved.mission ∧
    (split initial {plan with review := some (ballot "initial" "Other assembly")}).saved.mission = initial.saved.mission ∧
    before plan = 1/100 ∧ after plan = 1/4 ∧
    after votesOnly = 1/100 ∧ (split initial votesOnly).saved.mission = initial.saved.mission ∧
    after mixedPlan = 1/164 ∧ (split initial mixedPlan).saved.mission = initial.saved.mission := by
  have unmoved := adequacyOnly (l := initial) (p := votesOnly) (by simp [votesOnly])
  have low : after mixedPlan = 1/164 := by
    norm_num [mixedPlan,after,plan,a,b,Part.posterior,reading,evidence,update,provisional,
      LifecycleTurn.Examples.instrument,show ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  refine ⟨(rejected (unjudged rfl).2).1,(rejected ?_).1,(rejected ?_).1,?_,?_,?_,unmoved.2.2,low,
    (noRise (by rw [low]; norm_num [before,mixedPlan,a,b])).2⟩
  · rintro ⟨_,⟨_,h,v,_⟩,_⟩
    cases h
    contradiction
  · rintro ⟨_,⟨_,h,_,v,_⟩,_⟩
    cases h
    exact (by decide : "Other assembly" ≠ "Together the two facts exhaust Bool") v.1
  · norm_num [before,plan,a,b]
  · norm_num [after,plan,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · rw [unmoved.1]
    norm_num [before,votesOnly,a,b]

def lowParent := {whole with belief := some (1/50)}
def lowStart := {initial with saved := {initial.saved with mission :=
  {initial.saved.mission with rows := [lowParent]}}}
def lowPlan := {plan with parent := lowParent, parts :=
  [{a with share := 51/100, feasibility := reading "A" .recordedMismatch}, {b with share := 2/51}]}
def restated := {lowPlan with parts :=
  [{a with id := "C", statement := "Prove true directly", share := 51/100,
           vote := some (ballot "C" "Prove true directly"), feasibility := reading "C"},
   {b with id := "D", share := 2/51, vote := some (ballot "D" "Show false"), feasibility := reading "D"}]}

theorem retry :
    before lowPlan = 1/50 ∧ after lowPlan = 153/5494 ∧ before lowPlan < after lowPlan ∧
    ¬ accepts lowStart lowPlan ∧ (split lowStart lowPlan).saved.mission = lowStart.saved.mission ∧
    after restated = 4131/17018 ∧ accepts (split lowStart lowPlan) restated := by
  have bad : ¬ accepts lowStart lowPlan ∧ (split lowStart lowPlan).saved.mission = lowStart.saved.mission :=
    mismatch _ (List.mem_cons_self ..) _ rfl rfl
  refine ⟨?_,?_,?_,bad.1,bad.2,?_,⟨⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  rotate_left 4
  · apply typedParent
    · rw [bad.2]; simp [Available,lowStart,restated,lowPlan,plan]; rfl
    · unfold namesPresent; rw [bad.2]; simp [lowStart,initial,lowParent,whole,LifecycleStart.row]
  · norm_num [before,restated,lowPlan,lowParent,plan,a,b]
  · rw [bad.2]; simp [lowStart,initial]
  · have es : (split lowStart lowPlan).splits = [⟨lowStart.saved,lowPlan,false,lowPlan.parts.map Part.posterior,false⟩] := by rw [splitEntries,decide_eq_false bad.1]; rfl
    have nc : ∀ i j, ¬ ancestor (split lowStart lowPlan) i j := by
      intro i j h
      induction h with
      | single h => simp [es] at h
      | tail _ _ ih => exact ih
    have noTrail : (split lowStart lowPlan).saved.trail = [] := by rw [split,if_neg bad.1]; rfl
    unfold used; rw [bad.2,es,noTrail]; simp [lowStart,restated,lowPlan,plan,initial,lowParent,whole,
      LifecycleStart.row,LifecycleStart.Example.single,base,fresh,a,b]
    norm_num
    exact ⟨⟨by decide,fun h => (nc _ _ h).elim⟩,by decide,fun h => (nc _ _ h).elim⟩
  · intro v _
    cases v <;> simp [restated,lowPlan,plan,a,b]
  · have no : ¬ ∃ q : ℚ, 0 ≤ q ∧ q ^ 2 = 1/50 := by
      rintro ⟨q,h,e⟩
      apply irrational_sqrt_two
      refine ⟨10*q,?_⟩
      have eq : (q:ℝ)^2 = 1/50 := by simpa using congrArg (fun z : ℚ => (z:ℝ)) e
      push_cast
      rw [← Real.sqrt_sq (show 0 ≤ 10*(q:ℝ) by positivity)]
      congr 1
      nlinarith
    rw [show before restated = 1/50 by norm_num [before,restated,lowPlan,plan,a,b],
      show restated.parts.length = 2 from rfl,shares,if_neg (by decide),dif_neg no,if_neg (by norm_num)]
    norm_num [restated,lowPlan,plan,a,b,ratios,cut]
  · refine exampleFit _ _ true Finset.univ rfl rfl rfl rfl (by simp [restated,lowPlan,lowParent,whole,Filled]) ?_ ?_ ?_ (ok := by rw [split,if_neg bad.1]; rfl)
    · rw [bad.2]
      simp [lowStart,initial,restated,lowPlan,lowParent,plan,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,whole,Filled,base,fresh]
    · intro v _
      cases v <;> simp [restated,lowPlan,plan,a,b]
    · rw [bad.2]; rfl
  · simp [restated,lowPlan,plan,a,b,BuiltOK]
  · simp [restated,lowPlan,plan,lowParent,whole,LifecycleStart.row]
  · simp [restated,lowPlan,plan,a,b]
  · apply noSpare
    · have es : (split lowStart lowPlan).saved.splits = [⟨lowStart.saved,lowPlan,false,lowPlan.parts.map Part.posterior,false⟩] := by
        rw [show (split lowStart lowPlan).saved.splits = _ from splitEntries lowStart lowPlan,decide_eq_false bad.1]
        rfl
      simp [reservedNames,es]
    · unfold rowFacts; rw [bad.2]; simp [lowStart,initial,restated,lowPlan,plan,a,b]
  · simp [approved,reviewed,patternName,pattern,LifecycleFirstFit.proposal,restated,lowPlan,lowParent,plan,whole,LifecycleStart.row,LifecycleStart.Example.single,
      a,b,ballot,reading,voteOK,observedBy,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
  all_goals norm_num [after,before,restated,lowPlan,lowParent,plan,a,b,Part.posterior,reading,evidence,
    update,provisional,LifecycleTurn.Examples.instrument,show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def halfParent := {whole with belief := some (1/2)}
def halfStart := {initial with saved := {initial.saved with mission :=
  {initial.saved.mission with rows := [halfParent]}}}
def halfPlan (v w : ObservationValue) := {plan with
  parent := halfParent
  parts := [{a with share := 3/4, feasibility := reading "A" v},
    {b with share := 2/3, feasibility := reading "B" w}]}

theorem mixed :
    let yes := ObservationValue.passingWitness
    let no := ObservationValue.recordedMismatch
    after (halfPlan yes yes) = 243/266 ∧
    after (halfPlan yes no) = 27/154 ∧ after (halfPlan no yes) = 9/38 ∧
    (split halfStart (halfPlan yes no)).saved.mission = halfStart.saved.mission ∧
    (split halfStart (halfPlan no yes)).saved.mission = halfStart.saved.mission := by
  dsimp only
  refine ⟨?_,?_,?_,(noRise ?_).2,(noRise ?_).2⟩
  all_goals norm_num [after,before,halfPlan,plan,a,b,Part.posterior,reading,evidence,update,provisional,
    LifecycleTurn.Examples.instrument,show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

def changed (v : TypingObservation) := {plan with parts := [{a with vote := some v},b]}

theorem refusedVotes :
    let v := ballot "A" "Show true"
    (split initial (changed {v with evidence := {v.evidence with judge := "author"}})).saved.mission = initial.saved.mission ∧
    (split initial (changed {v with evidence := {v.evidence with holeId := "B"}})).saved.mission = initial.saved.mission ∧
    (split initial (changed {v with proposal := "Show false"})).saved.mission = initial.saved.mission := by
  dsimp only
  refine ⟨(rejected ?_).1,(rejected ?_).1,(rejected ?_).1⟩
  all_goals
    rintro ⟨_,⟨_,_,_,_,votes⟩,_⟩
    obtain ⟨_,_,hv,_,good,_⟩ := votes _ (List.mem_cons_self ..)
    cases hv
    simp [voteOK,observedBy,changed,plan,a,ballot,evidence,LifecycleTurn.Examples.obs,JudgeIndependent] at good

def changedReading (o : HoleObservation) :=
  {plan with parts := [{a with feasibility := some o},b]}

theorem refusedReadings :
    let o := {evidence .passingWitness with holeId := "A"}
    (split initial (changedReading {o with judge := "author"})).saved.mission = initial.saved.mission ∧
    (split initial (changedReading {o with holeId := "B"})).saved.mission = initial.saved.mission ∧
    (split initial (changedReading {o with artifactRevision := "other"})).saved.mission = initial.saved.mission := by
  dsimp only
  refine ⟨(rejected ?_).1,(rejected ?_).1,(rejected ?_).1⟩
  all_goals
    rintro ⟨_,⟨_,_,_,_,votes⟩,_⟩
    obtain ⟨_,_,hv,_,_,ho,good⟩ := votes _ (List.mem_cons_self ..)
    cases hv
    cases ho
    simp [observedBy,changedReading,plan,a,ballot,evidence,LifecycleTurn.Examples.obs,JudgeIndependent] at good

theorem refusedFits :
    (split initial {plan with fit := none}).saved.mission = initial.saved.mission ∧
    (split initial {plan with fit := some ({pattern whole true Finset.univ with rowId := "other"},.fits)}).saved.mission = initial.saved.mission ∧
    (split initial {plan with text := "B"}).saved.mission = initial.saved.mission := by
  exact ⟨(noFit rfl).2,(wrongRow _ _ rfl (by decide)).2,
    (outsideText _ _ rfl true (by simp [pattern]) (by decide)).2⟩

def library : ViewOn Bool := ⟨"","",[]⟩
def pass (t : Part Bool) : VerdictOn Bool :=
  .fill t.statement {evidence .passingWitness with holeId := t.id, artifactRevision := "fill"}
def filled (t : Part Bool) : Row :=
  {fill (child plan t) with belief := some (9/10)}
def firstA := apply library openParts (.attemptFill a.id) (pass a)
def firstB := apply library openParts (.attemptFill b.id) (pass b)
@[local simp] private theorem firstACurrent : firstA.current = none := by
  rw [firstA,pass,fillReadout,openCurrent]

@[local simp] private theorem firstBCurrent : firstB.current = none := by
  rw [firstB,pass,fillReadout,openCurrent]

@[local simp] theorem firstEntries : firstA.splits = openParts.splits ∧ firstB.splits = openParts.splits :=
  ⟨applySplits _ _ (.attemptFill a.id) (pass a) (by simp [pass,reviewMove]),
    applySplits _ _ (.attemptFill b.id) (pass b) (by simp [pass,reviewMove])⟩

@[local simp] theorem planEntries : openParts.splits =
    [⟨initial.saved,plan,true,[a.posterior,b.posterior],false⟩] := by
  rw [openParts,← show (split initial plan).splits = (split initial plan).saved.splits from rfl,splitEntries,decide_eq_true acceptedPlan]
  rfl

@[local simp] theorem newRevision (s : SavedOn Bool) (id : String) (o : HoleObservation)
    (fresh : o.artifactRevision = "fill")
    (known : s.splits = [⟨initial.saved,plan,true,[a.posterior,b.posterior],false⟩]) :
    ¬ repeatedRevision s id o := by
  simp [repeatedRevision,known,plan,a,b,reading,evidence,LifecycleTurn.Examples.obs,fresh]

theorem planOpen : ¬ complete (install initial.saved plan) plan := by
  intro h
  obtain ⟨r,hr,eq,_,ready⟩ := h a (by simp [plan])
  simp [install,replace,initial,plan,whole,LifecycleStart.row] at hr
  rcases hr with rfl|rfl
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
      base,fresh,replace,initial,plan,whole,LifecycleStart.row,goals,child,a,b] at ready
  · contradiction

@[local simp] theorem openHistory : openParts.trail = [] := by
  rw [openParts,split,if_pos acceptedPlan,restoreTrail]; rfl

@[local simp] theorem firstHistory :
    firstA.trail = [.fill a.statement {evidence .passingWitness with holeId := a.id, artifactRevision := "fill"}
        ((child plan a).belief.getD provisional.adequacy) (update ((child plan a).belief.getD provisional.adequacy) .passingWitness)] ∧
    firstB.trail = [.fill b.statement {evidence .passingWitness with holeId := b.id, artifactRevision := "fill"}
        ((child plan b).belief.getD provisional.adequacy) (update ((child plan b).belief.getD provisional.adequacy) .passingWitness)] := by
  have op : openParts.mission.rows = [child plan a,child plan b] := by
    rw [openParts,splitOpen _ _ acceptedPlan planOpen (by simp [Ledger.splits,initial,base,fresh])]
    simp [install,replace,initial,plan,whole,LifecycleStart.row]
  simp [firstA,firstB,op,apply,writeFill,pass,child,a,b,canFill,Available,JudgeIndependent,
    evidence,LifecycleTurn.Examples.obs,provisional]

theorem rows :
    openParts.mission.rows = [child plan a,child plan b] ∧
    firstA.mission.rows = [filled a,child plan b] ∧
    firstB.mission.rows = [child plan a,filled b] := by
  have op : openParts.mission.rows = [child plan a,child plan b] := by
    rw [openParts,splitOpen _ _ acceptedPlan planOpen (by simp [Ledger.splits,initial,base,fresh]) ]
    simp [install,replace,initial,plan,whole,LifecycleStart.row]
  refine ⟨op,?_⟩
  simp [firstA,firstB,op,apply,writeFill,pass,child,a,b,filled,fill,canFill,Available,restoreCompleted,restoreRows,complete,settled,plan,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,reading,
    update,provisional,LifecycleTurn.Examples.instrument,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    show openParts.mission.wantOf "A" = {true} from by rw [openParts,split,if_pos acceptedPlan,restoreGoals]; exact listed acceptedPlan.1 a (by simp [plan]),
    show openParts.mission.wantOf "B" = {false} from by rw [openParts,split,if_pos acceptedPlan,restoreGoals]; exact listed acceptedPlan.1 b (by simp [plan]),
    show openParts.mission.stated.holds = ∅ from by rw [openParts,splitOpen _ _ acceptedPlan planOpen (by simp [Ledger.splits,initial,base,fresh])]; rfl]
  norm_num
  simp only [or_and_right,exists_or]
  simp [Filled,show openParts.mission.wantOf "A" = {true} from by rw [openParts,split,if_pos acceptedPlan,restoreGoals]; exact listed acceptedPlan.1 a (by simp [plan]),
    show openParts.mission.wantOf "B" = {false} from by rw [openParts,split,if_pos acceptedPlan,restoreGoals]; exact listed acceptedPlan.1 b (by simp [plan])]

theorem wants :
    openParts.mission.wantOf "A" = {true} ∧ openParts.mission.wantOf "B" = {false} ∧
    openParts.mission.stated.holds = ∅ := by
  rw [openParts,splitOpen _ _ acceptedPlan planOpen (by simp [Ledger.splits,initial,base,fresh])]
  exact ⟨listed acceptedPlan.1 a (by simp [plan]), listed acceptedPlan.1 b (by simp [plan]),rfl⟩

theorem wantsAfterA :
    firstA.mission.wantOf "A" = {true} ∧ firstA.mission.wantOf "B" = {false} ∧
    firstA.mission.stated.holds = ∅ := by
  simp [firstA,apply,writeFill,pass,rows.1,child,a,b,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,restoreCompleted,restoreRows]
  split <;> exact wants

theorem wantsAfterB :
    firstB.mission.wantOf "A" = {true} ∧ firstB.mission.wantOf "B" = {false} ∧
    firstB.mission.stated.holds = ∅ := by
  simp [firstB,apply,writeFill,pass,rows.1,child,a,b,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,restoreCompleted,restoreRows]
  split <;> exact wants

theorem scores :
    (choose library openParts = .attemptFill a.id ∨ choose library openParts = .attemptFill b.id) ∧
    G library openParts (idle library openParts) = ↑stopG ∧ typeG < stopG ∧
    ∀ w : Work library openParts, w.val ≠ .stop → G library openParts w = ↑typeG := by
  have act : actions library openParts = {.attemptFill a.id,.attemptFill b.id,.stop} := by
    simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,wants,rows.1,child,a,b,LifecycleHoleWork.CanWork,canFill,Available]
    ext x; simp; tauto
  have stop : G library openParts (idle library openParts) = ↑stopG := by
    rw [directG, show prior openParts (idle library openParts).val = 1/2 from rfl,half,
      ← (LifecycleFirstStep.scores LifecycleStart.Example.single).2, LifecycleFirstStep.projection]
    rfl
  have score (w : Work library openParts) (ne : w.val ≠ .stop) : G library openParts w = ↑typeG := by
    have mem : w.val = .attemptFill a.id ∨ w.val = .attemptFill b.id := by simpa [act,ne] using w.property
    rw [directG]
    rcases mem with h|h <;> rw [h] <;> simp [prior,rows.1,child,a,b,Part.posterior,reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument,channel] <;>
      norm_num <;> rw [half, ← (LifecycleFirstStep.scores LifecycleStart.Example.single).1,
        LifecycleFirstStep.projection] <;> rfl
  refine ⟨?_,stop,LifecycleFirstStep.order,score⟩
  have ne : (best library openParts).val ≠ .stop := by
    intro h
    let w : Work library openParts := ⟨.attemptFill a.id,by simp [act]⟩
    have le : G library openParts (best library openParts) ≤ G library openParts w := (minimum library openParts).choose_spec w
    rw [show best library openParts = idle library openParts from Subtype.ext h,stop,score w (by simp [w]),
      EReal.coe_le_coe_iff] at le
    exact LifecycleFirstStep.order.not_ge le
  rw [choose_eq, if_neg (by simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,wants,rows.1,child,a,b])]
  simpa [act,ne] using (best library openParts).property

theorem afterMismatch :
    let s := apply library openParts (.attemptFill a.id)
      (.fill a.statement {evidence .recordedMismatch with holeId := a.id, artifactRevision := "fill"})
    prior s (.attemptFill a.id) = 1/10 ∧ prior s (.attemptFill b.id) = 1/2 ∧
    choose library s = .attemptFill b.id := by
  dsimp only
  have p := rows.1
  refine ⟨?_,?_,freshWins _ _ _ (.attemptFill a.id) ?_ ?_ rfl rfl ?_ ?_⟩ <;>
    simp [apply,writeFill,prior,actions,menu,delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,
      Filled,Finset.subset_iff,wants,p,child,a,b,LifecycleHoleWork.CanWork,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,reading,update,
      provisional,LifecycleTurn.Examples.instrument,show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide] <;> norm_num
  ext t
  simp
  tauto

theorem repeatedAttempt :
    let l := split initial plan
    let i := if choose library openParts = .attemptFill a.id then a else b
    let o := {evidence .passingWitness with holeId := i.id}
    (work library l (.fill i.statement o)).saved.mission = l.saved.mission ∧
    (work library l (.fill i.statement o)).saved.trail = l.saved.trail ++
      [.rejected (.attemptFill i.id) .reusedRevision (.fill i.statement o)] := by
  dsimp only
  apply refusedRevision
  · rcases scores.1 with h|h
    · rw [if_pos h]
      exact h
    · have ne : choose library openParts ≠ .attemptFill a.id := by rw [h]; decide
      rw [if_neg ne]
      exact h
  · let i := if choose library openParts = .attemptFill a.id then a else b
    have mem : i ∈ plan.parts := by unfold i; split <;> simp [plan]
    refine ⟨_,(splitEntries initial plan).symm ▸ List.mem_append_right _ (List.mem_singleton_self _),decide_eq_true acceptedPlan,i,mem,rfl,.inl ?_⟩
    unfold i
    split <;> exact ⟨_,rfl,rfl⟩

theorem uncheckedClick :
    let i := if choose library openParts = .attemptFill a.id then a else b
    let o := {evidence .passingWitness with holeId := i.id}
    (click library openParts (.fill i.statement o)).mission = openParts.mission ∧
    (click library openParts (.fill i.statement o)).trail = openParts.trail ++
      [.rejected (.attemptFill i.id) .reusedRevision (.fill i.statement o)] :=
  repeatedAttempt

theorem secondScores : Wins library firstA (.attemptFill b.id) typeG ∧ Wins library firstB (.attemptFill a.id) typeG := by
  have winning (s : SavedOn Bool) (i : String) (openRow : delivered s = false)
      (act : actions library s = {.attemptFill i, .stop}) (hp : prior s (.attemptFill i) = 1/2) :
      Wins library s (.attemptFill i) typeG := by
    simpa [hp] using two library s (.attemptFill i) openRow act rfl hp
  constructor
  · apply winning
    · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,wantsAfterA,rows.2.1,child,filled,fill,a,b]
    · simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,wantsAfterA,rows.2.1,child,filled,fill,a,b,LifecycleHoleWork.CanWork,canFill,Available]
      exact Finset.pair_comm _ _
    · norm_num [prior,List.find?_cons,show ("A" == "B") = false by decide,rows.2.1,child,filled,fill,a,b,
        Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · apply winning
    · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,wantsAfterB,rows.2.2,child,filled,fill,a,b]
    · simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,wantsAfterB,rows.2.2,child,filled,fill,a,b,LifecycleHoleWork.CanWork,canFill,Available]
      exact Finset.pair_comm _ _
    · norm_num [prior,List.find?_cons,rows.2.2,child,filled,fill,a,b,Part.posterior,reading,evidence,
        update,provisional,LifecycleTurn.Examples.instrument]

def run (x y : Part Bool) := click library (click library openParts (pass x)) (pass y)
theorem deliveredBoth :
    let result := if choose library openParts = .attemptFill a.id then run a b else run b a
    delivered result = true ∧ result.mission.rows =
      [{fill whole with belief := some (81/100)}, filled a, filled b] ∧
    belief openParts plan = 1/4 ∧ belief firstA plan = 9/20 ∧ belief firstB plan = 9/20 ∧
    belief result plan = 81/100 := by
  dsimp only
  rcases scores.1 with h|h <;> first
  | rw [if_pos h,run,click,click,h,show apply library openParts (.attemptFill a.id) (pass a) = firstA from rfl,
      secondScores.1.1]
  | rw [if_neg (by rw [h]; decide),run,click,click,h,show apply library openParts (.attemptFill b.id) (pass b) = firstB from rfl,
      secondScores.2.1]
  all_goals
    simp [apply,writeFill,pass,List.find?_cons,rows.1,rows.2.1,rows.2.2,canFill,Available,JudgeIndependent,evidence,restoreCompleted,firstEntries,
      LifecycleTurn.Examples.obs,delivered,settled,restoreRows,parentNow,complete,absent,joined,canRejoin,whole,LifecycleStart.row,Filled,belief,prior,plan,
      child,a,b,filled,fill,Part.posterior,reading,update,provisional,
      LifecycleTurn.Examples.instrument]
    norm_num
def readyPart (v : ObservationValue) :=
  {a with built := some (a.statement,{evidence v with holeId := a.id, author := "worker", artifactRevision := "built"})}
def partialPlan (v : ObservationValue) := {plan with parts := [readyPart v,b]}
def operatorPart := {b with resolver := .operator}
def reservedPlan := {plan with parts := [a,operatorPart]}

theorem acceptedCases : accepts initial (partialPlan .passingWitness) ∧ accepts initial reservedPlan := by
  constructor
  all_goals
    refine ⟨{acceptedPlan.1 with parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_, names := ?_},?_,acceptedPlan.2.2⟩
    · simp [partialPlan,readyPart,reservedPlan,operatorPart,plan,a,b,used,initial,whole,
        LifecycleStart.row,LifecycleStart.Example.single,base,fresh]
      norm_num
      decide
    · intro v _
      cases v <;> simp [partialPlan,readyPart,reservedPlan,operatorPart,plan,a,b]
    · refine exampleFit _ _ true Finset.univ rfl rfl rfl rfl (by simp [partialPlan,reservedPlan,plan,whole,Filled]) ?_ ?_ rfl
      · simp [initial,partialPlan,reservedPlan,plan,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,whole,Filled,base,fresh]
      · intro v _
        cases v <;> simp [partialPlan,readyPart,reservedPlan,operatorPart,plan,a,b]
    · simp [partialPlan,readyPart,reservedPlan,operatorPart,plan,a,b,BuiltOK,JudgeIndependent,evidence,
        LifecycleTurn.Examples.obs,provisional,reading]
    · simp [partialPlan,readyPart,reservedPlan,operatorPart,plan,a,b]
    · apply noSpare
      · simp [reservedNames,initial,base,fresh]
      · simp [rowFacts,initial,partialPlan,readyPart,reservedPlan,operatorPart,plan,a,b,base,fresh]
    · simp [approved,reviewed,patternName,pattern,LifecycleFirstFit.proposal,partialPlan,readyPart,
        reservedPlan,operatorPart,plan,whole,LifecycleStart.row,LifecycleStart.Example.single,a,b,ballot,reading,
        voteOK,observedBy,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

def bothBuilt := {plan with parts := [readyPart .passingWitness,
  {b with built := some (b.statement,{evidence .passingWitness with holeId := b.id, author := "worker",artifactRevision := "other built"})}]}

theorem builtAccepted : accepts initial bothBuilt := by
  refine ⟨{acceptedPlan.1 with parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_, names := ?_},?_,acceptedPlan.2.2⟩
  · simp [bothBuilt,readyPart,plan,a,b,used,initial,whole,LifecycleStart.row,LifecycleStart.Example.single,base,fresh]
    norm_num
    decide
  · intro v _
    cases v <;> simp [bothBuilt,readyPart,plan,a,b]
  · refine exampleFit _ _ true Finset.univ rfl rfl rfl rfl (by simp [bothBuilt,plan,whole,Filled]) ?_ ?_ rfl
    · simp [initial,bothBuilt,plan,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,whole,Filled,base,fresh]
    · intro v _
      cases v <;> simp [bothBuilt,readyPart,plan,a,b]
  · simp [bothBuilt,readyPart,plan,a,b,BuiltOK,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,reading]
  · simp [bothBuilt,readyPart,plan,a,b]
  · apply noSpare
    · simp [reservedNames,initial,base,fresh]
    · simp [rowFacts,initial,bothBuilt,readyPart,plan,a,b,base,fresh]
  · simp [approved,reviewed,patternName,pattern,LifecycleFirstFit.proposal,bothBuilt,readyPart,
      plan,whole,LifecycleStart.row,LifecycleStart.Example.single,a,b,ballot,reading,
      voteOK,observedBy,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

theorem builtBack :
    let s := (split initial bothBuilt).saved
    s.mission.rows = [{fill whole with belief := some (81/100)}, filled a, filled b] ∧
    delivered s = true ∧ choose library s = .done := by
  dsimp only
  have eq : (split initial bothBuilt).saved.mission.rows =
      [{fill whole with belief := some (81/100)}, filled a, filled b] := by
    rw [split,if_pos builtAccepted,decide_eq_true builtAccepted]
    simp only [restoreCompleted,Ledger.splits,initial,base,fresh,
      List.nil_append,List.foldr_cons,List.foldr_nil]
    simp [restoreRows,complete,absent,install,replace,bothBuilt,readyPart,plan,whole,LifecycleStart.row,
      child,filled,fill,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument,
      settled,Filled,joined,parentNow,belief,goals,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held]
    norm_num
  have deliveredNow : delivered (split initial bothBuilt).saved = true := by
    simp [delivered,eq,settled,filled,fill,whole,LifecycleStart.row,child,a,b,Filled]
  exact ⟨eq,deliveredNow,by simp [choose,decision,deliveredNow]⟩

theorem refusesBuiltMismatch : (split initial (partialPlan .recordedMismatch)).saved.mission = initial.saved.mission :=
  (badBuild _ (List.mem_cons_self ..) _ _ rfl rfl).2

def reused := {a with built := some (a.statement,{evidence .passingWitness with holeId := a.id, author := "worker"})}
def repeated := {plan with parts := [reused,b]}

theorem refusesRepeated : ¬ accepts initial repeated ∧ (split initial repeated).saved.mission = initial.saved.mission :=
  sameRevision reused (List.mem_cons_self ..) _ _ _ rfl rfl rfl

def partialStart := (split initial (partialPlan .passingWitness)).saved
def reservedStart := (split initial reservedPlan).saved
@[local simp] private theorem partialCurrent : partialStart.current = none := by
  rw [partialStart,splitReadout]
  rfl

@[local simp] private theorem reservedCurrent : reservedStart.current = none := by
  rw [reservedStart,splitReadout]
  rfl


theorem partialOpen : ¬ complete (install initial.saved (partialPlan .passingWitness)) (partialPlan .passingWitness) := by
  intro h
  obtain ⟨r,hr,eq,_,ready⟩ := h b (by simp [partialPlan])
  simp [install,replace,initial,partialPlan,plan,whole,LifecycleStart.row] at hr
  rcases hr with rfl|rfl
  · contradiction
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
      base,fresh,replace,initial,partialPlan,readyPart,plan,whole,LifecycleStart.row,goals,child,a,b,fill] at ready

theorem reservedOpen : ¬ complete (install initial.saved reservedPlan) reservedPlan := by
  intro h
  obtain ⟨r,hr,eq,_,ready⟩ := h a (by simp [reservedPlan])
  simp [install,replace,initial,reservedPlan,plan,whole,LifecycleStart.row] at hr
  rcases hr with rfl|rfl
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
      base,fresh,replace,initial,reservedPlan,operatorPart,plan,whole,LifecycleStart.row,goals,child,a,b] at ready
  · contradiction

theorem startingRows :
    partialStart.mission.rows = [filled a,child plan b] ∧
    reservedStart.mission.rows = [child plan a,child plan operatorPart] := by
  rw [partialStart,reservedStart,splitOpen _ _ acceptedCases.1 partialOpen (by simp [Ledger.splits,initial,base,fresh]),splitOpen _ _ acceptedCases.2 reservedOpen (by simp [Ledger.splits,initial,base,fresh])]
  simp [install,replace,initial,partialPlan,readyPart,reservedPlan,plan,whole,LifecycleStart.row,
    child,filled,fill,a,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num

theorem startingGoals :
    partialStart.mission.wantOf "A" = {true} ∧ partialStart.mission.wantOf "B" = {false} ∧
    partialStart.mission.stated.holds = ∅ ∧
    reservedStart.mission.wantOf "A" = {true} ∧ reservedStart.mission.wantOf "B" = {false} ∧
    reservedStart.mission.stated.holds = ∅ := by
  rw [partialStart,reservedStart,splitOpen _ _ acceptedCases.1 partialOpen (by simp [Ledger.splits,initial,base,fresh]),splitOpen _ _ acceptedCases.2 reservedOpen (by simp [Ledger.splits,initial,base,fresh])]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem starts :
    choose library partialStart = .attemptFill b.id ∧ choose library reservedStart = .attemptFill a.id := by
  have wins (s : SavedOn Bool) (i : String) (openRow : delivered s = false)
      (act : actions library s = {.attemptFill i, .stop}) (hp : prior s (.attemptFill i) = 1/2) :
      choose library s = .attemptFill i :=
    (two library s (.attemptFill i) openRow act rfl hp).1
  constructor
  · apply wins
    · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,startingRows.1,
        startingGoals,child,filled,fill,a,b]
    · simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,startingRows.1,
        startingGoals,child,filled,fill,a,b,
        LifecycleHoleWork.CanWork,canFill,Available]
      exact Finset.pair_comm _ _
    · norm_num [prior,List.find?_cons,show ("A" == "B") = false by decide,startingRows.1,child,filled,fill,a,b,
        Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · apply wins
    · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,startingRows.2,
        startingGoals,operatorPart,child,a,b]
    · simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,startingRows.2,
        startingGoals,operatorPart,child,a,b,
        LifecycleHoleWork.CanWork,canFill,Available]
      exact Finset.pair_comm _ _
    · norm_num [prior,List.find?_cons,startingRows.2,child,a,Part.posterior,reading,evidence,update,
        provisional,LifecycleTurn.Examples.instrument]

def partialEnd := click library partialStart (pass b)
def reservedEnd := click library reservedStart (pass a)
@[local simp] theorem reservedEntries : reservedStart.splits =
    [⟨initial.saved,reservedPlan,true,reservedPlan.parts.map Part.posterior,false⟩] := by
  rw [reservedStart,← show (split initial reservedPlan).splits = (split initial reservedPlan).saved.splits from rfl,splitEntries,decide_eq_true acceptedCases.2]
  rfl

@[local simp] theorem partialHistory : partialStart.trail = [] ∧ reservedStart.trail = [] := by
  constructor
  · rw [partialStart,split,if_pos acceptedCases.1,restoreTrail]; rfl
  · rw [reservedStart,split,if_pos acceptedCases.2,restoreTrail]; rfl

theorem partialDelivery :
    before (partialPlan .passingWitness) = 1/100 ∧ after (partialPlan .passingWitness) = 1/4 ∧
    belief partialStart (partialPlan .passingWitness) = 9/20 ∧
    belief partialEnd (partialPlan .passingWitness) = 81/100 ∧ delivered partialEnd = true ∧
    partialEnd.mission.rows = [{fill whole with belief := some (81/100)}, filled (readyPart .passingWitness), filled b] := by
  rw [partialEnd,click,starts.1]
  simp [apply,writeFill,pass,List.find?_cons,startingRows.1,canFill,Available,JudgeIndependent,evidence,restoreCompleted,repeatedRevision,
    show partialStart.splits = [⟨initial.saved,partialPlan .passingWitness,true,(partialPlan .passingWitness).parts.map Part.posterior,false⟩] from by rw [partialStart,← show (split initial (partialPlan .passingWitness)).splits = (split initial (partialPlan .passingWitness)).saved.splits from rfl,splitEntries,decide_eq_true acceptedCases.1]; rfl,
    LifecycleTurn.Examples.obs,delivered,settled,restoreRows,parentNow,complete,absent,joined,canRejoin,whole,LifecycleStart.row,Filled,belief,prior,plan,
    partialPlan,readyPart,child,a,b,filled,fill,Part.posterior,reading,update,provisional,
    LifecycleTurn.Examples.instrument,after,before]
  norm_num

theorem reservedStop :
    delivered reservedEnd = false ∧ choose library reservedEnd = .stop ∧
    click library reservedEnd .nothing = reservedEnd := by
  have rows' : reservedEnd.mission.rows = [filled a,child plan operatorPart] := by
    rw [reservedEnd,click,starts.2]
    simp [apply,writeFill,pass,repeatedRevision,restoreCompleted,restoreRows,complete,reservedPlan,startingRows.2,child,operatorPart,b,a,filled,fill,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,reading,
      update,provisional,LifecycleTurn.Examples.instrument,settled,Filled,held,Finset.subset_iff,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,startingGoals.2.2.2,plan]
    norm_num
    simp only [or_and_right,exists_or]
    simp [Filled,startingGoals.2.2.2]
  have goals' : reservedEnd.mission.wantOf "A" = {true} ∧ reservedEnd.mission.wantOf "B" = {false} ∧
      reservedEnd.mission.stated.holds = ∅ := by
    rw [reservedEnd,click,starts.2]
    simp [apply,writeFill,pass,repeatedRevision,restoreCompleted,restoreRows,complete,reservedPlan,startingRows.2,child,a,canFill,Available,JudgeIndependent,evidence,b,operatorPart,reading,
      LifecycleTurn.Examples.obs,provisional]
    split <;> exact startingGoals.2.2.2
  have openRow : delivered reservedEnd = false := by
    simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,rows',goals',
      operatorPart,child,filled,fill,a,b]
  have only : actions library reservedEnd = {Action.stop} := by
    simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,rows',goals',
      operatorPart,child,filled,fill,a,b,LifecycleHoleWork.CanWork,canFill,Available]
  have stop : choose library reservedEnd = .stop := by
    rw [choose_eq,if_neg (by simp [openRow])]
    simpa [only] using (best library reservedEnd).property
  exact ⟨openRow,stop,by rw [click,stop]; rfl⟩

namespace LemmaStep

/-- A typed single fact. B establishes the lemma; A uses it to
establish the original fact. The two votes do not hold either fact. -/
def start : Ledger Bool := ⟨{base with mission := {base.mission with rows := [whole]}}⟩
def final := {a with needs := ["B"]}
def proposal : Proposal Bool :=
  let text := "Use false to establish true"
  ⟨whole,"author",text,some (reviewed whole true {true} text),[b,final],
    "Both",some (pattern whole true {true},.fits),fun _ => .mission,"",[],""⟩

theorem valid : accepts start proposal := by
  refine ⟨⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact typedParent _ _ ⟨by simp [start,proposal],rfl⟩ (by simp [namesPresent,start,whole,LifecycleStart.row])
  · norm_num [whole,before,proposal,final,a,b]
  · simp [start]
  · simp [proposal,final,a,b,used,start,whole,LifecycleStart.row,LifecycleStart.Example.single,base,fresh]
    norm_num
    decide
  · intro v hv
    exact ⟨final,by simp [proposal],by simpa [start,base,fresh,whole,LifecycleStart.row,proposal,final,a] using hv⟩
  · rw [show before proposal = (1/10:ℚ)^2 by norm_num [before,proposal,final,a,b],
      show proposal.parts.length = 2 from rfl,shares_equal (1/10) (by norm_num) 2 (by decide)]
    rfl
  · refine exampleFit _ _ true {true} rfl rfl rfl rfl (by simp [proposal,whole,Filled]) ?_ ?_ rfl
    · simp [start,proposal,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,whole,Filled,base,fresh]
    · exact fun v h => ⟨final,by simp [proposal],h⟩
  · simp [proposal,final,a,b,BuiltOK]
  · simp [proposal,whole,LifecycleStart.row]
  · simp [proposal,final,a,b]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,proposal,final,a,b,start,whole,
      LifecycleStart.row,base,fresh,LifecycleStart.start,spareNames]
  · simp [approved,reviewed,patternName,pattern,LifecycleFirstFit.proposal,proposal,whole,LifecycleStart.row,
      LifecycleStart.Example.single,final,a,b,ballot,reading,voteOK,observedBy,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,proposal,final,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

theorem requiresNeed : ¬ accepts start {proposal with parts := [b,a]} := by
  intro h
  have allowed := (h.1.parts a (by simp)).2.2.2.2.2.2.2.1 whole (by simp [start])
  simp [a,start,base,fresh,whole,LifecycleStart.row] at allowed

theorem requiresLast : ¬ accepts start {proposal with parts := [final,b]} := by
  intro h
  have allowed := (h.1.parts final (by simp)).2.2.2.2.2.2.2.1 whole (by simp [start])
  simp [a,final,b,start,base,fresh,whole,LifecycleStart.row] at allowed

theorem once : {true} ∈ ancestralGoals (split start proposal) final.id ∧
    ∀ q : Proposal Bool, q.parent.hole.id = final.id → accepts (split start proposal) q →
      ∀ part ∈ q.parts, part.goal ≠ {true} := by
  have mem : {true} ∈ ancestralGoals (split start proposal) final.id :=
    childAncestors valid final (by simp [proposal]) (Finset.mem_insert_self _ _)
  refine ⟨mem,fun q same ok part hp eq => ?_⟩
  exact noAncestorRepeat ok.1 part hp (by rw [same,eq]; exact mem)

def parts := (split start proposal).saved

@[local simp] private theorem partsReading : parts.current.bind (·.chances) = none := by
  rw [parts,splitReadout]
  rfl
def useLemma := VerdictOn.fill (V := Bool) final.statement
  {evidence .passingWitness with holeId := final.id, artifactRevision := "fill"} ["B"]
def early := apply library parts (.attemptFill final.id) useLemma
def finished := apply library early (.attemptFill b.id) (pass b)

theorem table : parts.mission.rows = [child proposal b,child proposal final] ∧
    parts.mission.wantOf "B" = {false} ∧ parts.mission.wantOf "A" = {true} ∧
    parts.mission.stated.holds = ∅ ∧ parts.splits =
      [⟨start.saved,proposal,true,[b.posterior,final.posterior],false⟩] := by
  have openRow : ¬ complete (install start.saved proposal) proposal := by
    intro done
    obtain ⟨r,hr,id,_,ready⟩ := done b (by simp [proposal])
    simp [install,replace,start,proposal,whole,LifecycleStart.row] at hr
    rcases hr with rfl|rfl
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
        install,base,fresh,replace,start,proposal,whole,LifecycleStart.row,goals,child,final,a,b] at ready
    · contradiction
  have record := splitEntries start proposal
  rw [decide_eq_true valid] at record
  refine ⟨?_,?_,?_,?_,record⟩
  all_goals rw [parts,splitOpen _ _ valid openRow (by simp [Ledger.splits,start,base,fresh])]
  · simp [install,replace,start,proposal,whole,LifecycleStart.row]
  · exact listed valid.1 b (by simp [proposal])
  · exact listed valid.1 final (by simp [proposal])
  · rfl

theorem beforeLemma : finish parts = ∅ ∧ assumed parts (child proposal final) = ["B"] ∧
    canFill parts (child proposal final) final.id := by
  have no : finish parts = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    rcases LifecycleFirstFit.factsHeld.mp h with st|⟨r,hr,credit,_⟩
    · rw [table.2.2.2.1] at st
      exact Finset.notMem_empty _ st
    · have filled := LifecyclePlanBoundary.creditFilled _ _ credit
      rw [table.1] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [Filled,child,b,final,a] at filled
  have win : beats parts "B" := by
    simp [beats,prior,table.1,child,proposal,b,final,a,Part.posterior,reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
    norm_num
    apply liveHalf
    rw [parts,splitReadout]
    rfl
  have assume : assumed parts (child proposal final) = ["B"] := by
    have notYet : ¬met parts "B" := by
      rintro ⟨r,hr,id,ready⟩
      rw [table.1] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · rcases ready with credit|⟨_,sub⟩
        · have f := LifecyclePlanBoundary.creditFilled _ _ credit
          simp [Filled,child,b] at f
        · change parts.mission.wantOf "B" ⊆ finish parts at sub
          simp [table.2.1,no] at sub
      · contradiction
    simp [assumed,table.1,child,proposal,final,a,b,win,notYet]
  refine ⟨no,assume,?_⟩
  refine ⟨⟨by rw [table.1]; simp,rfl⟩,by simp [child,final,a],rfl,⟨_,rfl⟩,?_⟩
  rw [waitingNeed,assume]
  simp [child,proposal,final,a]

def lemmaRow := child proposal b
def stepRow := child proposal final
def filledStep := {fill stepRow with belief := some (9/10)}
def filledLemma := {fill lemmaRow with belief := some (9/10)}
def written := writeFill parts filledStep (.fill final.statement
  {evidence .passingWitness with holeId := final.id, artifactRevision := "fill"} (1/2) (9/10) ["B"])

theorem wrote : early = restoreCompleted written := by
  have row : parts.mission.rows.find? (fun r => r.hole.id == final.id) = some stepRow := by
    rw [table.1]; rfl
  have fresh : ¬ repeatedRevision parts final.id
      {evidence .passingWitness with holeId := final.id, artifactRevision := "fill"} := by
    simp [repeatedRevision,table.2.2.2.2,proposal,final,a,b,reading,evidence,LifecycleTurn.Examples.obs]
  have ok : canFill parts stepRow final.id := beforeLemma.2.2
  have usable : assumed parts stepRow = ["B"] := beforeLemma.2.1
  simp only [early,apply,useLemma,ordinaryVerdict,ordinaryAudit,and_true]
  have trail : parts.trail = [] := by
    rw [parts,split,if_pos valid,restoreTrail]; rfl
  rw [if_neg (fun h => fresh (h.2.resolve_right (by simp [trail]))),row]
  dsimp only
  rw [if_pos (by simp [ok,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,usable]; exact ⟨rfl,rfl⟩)]
  have atRow : prior parts (.attemptFill final.id) = 1/2 := by
    rw [priorWithoutReading _ _ partsReading,storedPrior,row]
    norm_num [stepRow,child,final,a,proposal,Part.posterior,reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
  rw [atRow]
  simp [written,filledStep,stepRow,child,final,a,proposal,fill,Part.posterior,reading,evidence,
    update,provisional,LifecycleTurn.Examples.instrument]
  norm_num

theorem pendingRows : written.mission.rows = [lemmaRow,filledStep] ∧
    ¬ LifecyclePlanBoundary.credited written.mission filledStep := by
  have rs : written.mission.rows = [lemmaRow,filledStep] := by
    rw [written,writeFill,table.1]
    rfl
  refine ⟨rs,fun h => ?_⟩
  apply h (fun t => t ∉ written.mission.rows) _ (by simp [rs])
  intro t f need mem
  rw [rs] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · simp [Filled,lemmaRow,child,b] at f
  · have g : written.mission.wantOf "B" = {false} := table.2.1
    have facts : written.mission.stated.holds = ∅ := table.2.2.2.1
    simp [LifecyclePlanBoundary.supports,rs,filledStep,fill,stepRow,child,proposal,final,a,lemmaRow,b,g,facts] at need

theorem waiting : early = written ∧ finish written = ∅ := by
  have rs := pendingRows.1
  have no : finish written = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v h
    rcases LifecycleFirstFit.factsHeld.mp h with st|⟨t,ht,credited,_⟩
    · rw [show written.mission.stated.holds = ∅ from table.2.2.2.1] at st
      exact Finset.notMem_empty _ st
    · rw [rs] at ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · have f := LifecyclePlanBoundary.creditFilled _ _ credited
        simp [Filled,lemmaRow,child,b] at f
      · exact pendingRows.2 credited
  have unfilled : ¬ settled written lemmaRow := by
    have g : written.mission.wantOf "B" = {false} := table.2.1
    rintro (credit|⟨_,sub⟩)
    · have f := LifecyclePlanBoundary.creditFilled _ _ credit
      simp [Filled,lemmaRow,child,b] at f
    · change written.mission.wantOf "B" ⊆ finish written at sub
      simp [no,g] at sub
  have incomplete : ¬ complete written proposal := by
    intro h
    obtain ⟨t,ht,id,_,ok⟩ := h b (by simp [proposal])
    rw [rs] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact unfilled ok
    · contradiction
  have entries : written.splits = [⟨start.saved,proposal,true,[b.posterior,final.posterior],false⟩] := table.2.2.2.2
  refine ⟨?_,no⟩
  rw [wrote]
  simp [restoreCompleted,entries,restoreRows,incomplete]

theorem withAssumption :
    early.trail = parts.trail ++ [.fill final.statement
      {evidence .passingWitness with holeId := final.id, artifactRevision := "fill"} (1/2) (9/10) ["B"]] ∧
    finish early = ∅ ∧ delivered early = false := by
  rw [waiting.1]
  refine ⟨rfl,waiting.2,?_⟩
  have unfilled : ¬ settled written lemmaRow := by
    have g : written.mission.wantOf "B" = {false} := table.2.1
    rintro (credit|⟨_,sub⟩)
    · have f := LifecyclePlanBoundary.creditFilled _ _ credit
      simp [Filled,lemmaRow,child,b] at f
    · change written.mission.wantOf "B" ⊆ finish written at sub
      simp [waiting.2,g] at sub
  rw [delivered,pendingRows.1]
  simp [unfilled,show lemmaRow.scope = .inScope from rfl]

def resolved := writeFill written filledLemma (.fill b.statement
  {evidence .passingWitness with holeId := b.id, artifactRevision := "fill"} (1/2) (9/10) [])

theorem released : finished = restoreRows resolved proposal := by
  have wait : early = written := waiting.1
  have entries : written.splits = [⟨start.saved,proposal,true,[b.posterior,final.posterior],false⟩] := table.2.2.2.2
  have row : written.mission.rows.find? (fun r => r.hole.id == b.id) = some lemmaRow := by
    rw [pendingRows.1]; rfl
  have old : ¬ repeatedRevision written b.id
      {evidence .passingWitness with holeId := b.id, artifactRevision := "fill"} := by
    simp [repeatedRevision,entries,proposal,final,a,b,reading,evidence,LifecycleTurn.Examples.obs]
  have ok : canFill written lemmaRow b.id := by
    simp [canFill,Available,waitingNeed,pendingRows.1,lemmaRow,child,proposal,b]
  have assume : assumed written lemmaRow = [] := assumedEmpty _ _ rfl
  simp only [finished,wait,apply,pass,ordinaryVerdict,ordinaryAudit,and_true]
  have unseen : seenFill written b.id b.statement "fill" = false := by
    have trail : parts.trail = [] := by
      rw [parts,split,if_pos valid,restoreTrail]; rfl
    simp [written,writeFill,final,a,b,trail]
  rw [if_neg (fun h => old (h.2.resolve_right (fun e => Bool.false_ne_true (unseen.symm.trans e)))),row]
  dsimp only
  rw [if_pos (by simp [ok,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,assume]; exact ⟨rfl,rfl⟩)]
  have effect : restoreCompleted resolved = restoreRows resolved proposal := by
    have es : resolved.splits = [⟨start.saved,proposal,true,[b.posterior,final.posterior],false⟩] := entries
    simp [restoreCompleted,es]
  rw [← effect]
  have noReading : chanceReading written = none := partsReading
  have atRow : prior written (.attemptFill b.id) = 1/2 := by
    rw [priorWithoutReading _ _ noReading,storedPrior,row]
    norm_num [lemmaRow,child,b,proposal,Part.posterior,reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
  rw [atRow]
  simp [resolved,filledLemma,lemmaRow,child,b,proposal,fill,Part.posterior,reading,evidence,
    update,provisional,LifecycleTurn.Examples.instrument]
  norm_num

theorem deliveredStep :
    finish finished = Finset.univ ∧ delivered finished = true ∧
    finished.mission.rows.map (·.hole.id) = ["initial","B","A"] ∧ actions library finished = {.stop} := by
  have rows : resolved.mission.rows = [filledLemma,filledStep] := by
    rw [resolved,writeFill,pendingRows.1]
    rfl
  have lemmaDone : settled resolved filledLemma := by
    apply filledDone
    · simp [Filled,filledLemma,fill,lemmaRow,child,b]
    · simp [filledLemma,fill,lemmaRow,child,proposal,b]
  have stepDone : settled resolved filledStep := by
    apply filledDone
    · simp [Filled,filledStep,fill,stepRow,child,final,a]
    · intro i hi
      have eq : i = "B" := by simpa [filledStep,fill,stepRow,child,proposal,final,a] using hi
      exact ⟨filledLemma,by rw [rows]; simp,eq.symm,lemmaDone⟩
  have done : delivered resolved = true := by
    rw [delivered,rows]
    simp [lemmaDone,stepDone]
  have completeNow : complete resolved proposal := by
    intro part hp
    simp [proposal] at hp
    rcases hp with rfl|rfl
    · exact ⟨filledLemma,by rw [rows]; simp,rfl,rfl,lemmaDone⟩
    · exact ⟨filledStep,by rw [rows]; simp,rfl,rfl,stepDone⟩
  have gone : absent resolved proposal := by
    simp [absent,rows,filledLemma,filledStep,fill,lemmaRow,stepRow,child,proposal,whole,LifecycleStart.row,final,a,b]
  have parent : complete resolved proposal → settled (restoreRows resolved proposal) (parentNow resolved proposal) :=
    restoredParent valid.1 resolved (by
      intro part hp
      simp [proposal] at hp
      rcases hp with rfl|rfl
      · exact table.2.1
      · exact table.2.2.1) (by
      change parts.mission.wantOf _ = _
      exact splitKeepsGoal valid _ (by simp [proposal,whole,LifecycleStart.row,a,b,final,start]))
  rw [released]
  refine ⟨?_,restoredDelivered _ _ parent done,?_,restoredIdle library _ _ done parent⟩
  · have all : finish resolved = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      cases v
      · exact LifecycleFirstFit.factsHeld.mpr (sources resolved filledLemma (by rw [rows]; simp) lemmaDone
          (show false ∈ resolved.mission.wantOf "B" by rw [show resolved.mission.wantOf "B" = {false} from table.2.1];simp))
      · exact LifecycleFirstFit.factsHeld.mpr (sources resolved filledStep (by rw [rows]; simp) stepDone
          (show true ∈ resolved.mission.wantOf "A" by rw [show resolved.mission.wantOf "A" = {true} from table.2.2.1];simp))
    exact Finset.eq_univ_of_forall fun v => keptFacts _ _ (by rw [all]; simp)
  · rw [restoreRows,if_pos ⟨completeNow,gone⟩,rows]
    simp [parentId,joinedFields,proposal,whole,LifecycleStart.row,filledLemma,filledStep,fill,lemmaRow,stepRow,child,final,a,b]

end LemmaStep
end Example
end
end DarkTower.WarMachine.LifecycleSplit
