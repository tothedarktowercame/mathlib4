import DarkTower.WarMachine.SelectionLiveInputs

/-!
For each benefit, keep one latest state per mission. Only started reports
pending. A disagreement at any shared timestamp refuses, even if superseded.
Consequently repeat freedom requires a compatible insertion. The input is
the state-record slice since the saved belief. Other record kinds are counted
outside that slice. The pending channel and this interpretation are supplied.
-/
namespace DarkTower.WarMachine.SelectionBenefitObservations
open R1ThreeAxes R1ThreeAxesWitness SelectionR1
inductive State where
  | started | backlog | notInRun | completed
  deriving DecidableEq
structure Record (B : Type) where
  mission : String
  about : List B
  «at» : ℕ
  state : State
inductive Refusal where
  | conflict (mission : String) (time : ℕ)
  deriving DecidableEq
abbrev Event := String × ℕ × State
def unreadCount {D : Type} (other : List D) := other.length
variable {B : Type} [DecidableEq B] (rs : List (Record B)) (b : B)
def event (r : Record B) : Event := (r.mission,r.at,r.state)
def table := ((rs.filter fun r => decide (b ∈ r.about)).map event).toFinset
def ids (a : Finset Event) := a.image Prod.fst
def peak (a : Finset Event) (m : String) := (a.filter (·.1 = m)).sup fun e => e.2.1
def bad (a : Finset Event) := (a.filter fun e => decide (∃ z ∈ a, e.1 = z.1 ∧ e.2.1 = z.2.1 ∧ e.2.2 ≠ z.2.2)).image fun e => toLex (e.1,e.2.1)
def check (a : Finset Event) : Except Refusal (Finset Event) :=
  match (bad a).sort.head? with
  | none => .ok a
  | some k => .error (.conflict (ofLex k).1 (ofLex k).2)
noncomputable def latest (m : String) : Except Refusal (Option (ℕ × State)) :=
  (check ((table rs b).filter (·.1 = m))).map fun a =>
    let t := peak a m
    ((a.filter (fun e => e.2.1 = t)).toList.head?).map Prod.snd
def active (a : Finset Event) := (ids a).filter fun m => (m,peak a m,State.started) ∈ a
def sources := (check (table rs b)).map fun a => (active a).sort
def decode := (sources rs b).map fun xs => xs.map (fun _ => true)
theorem atMostOne {xs} (h : decode rs b = .ok xs) : xs.length ≤ (ids (table rs b)).card := by
  unfold decode sources check at h
  split at h
  · cases h
    rw [List.length_map, Finset.length_sort]
    exact Finset.card_filter_le _ _
  · cases h
theorem onlyTrue {xs} (h : decode rs b = .ok xs) : xs = List.replicate xs.length true := by
  unfold decode at h
  cases e : sources rs b <;> rw [e] at h <;> cases h
  simp
theorem orderFree {ys} (h : rs.Perm ys) : decode rs b = decode ys b := by
  unfold decode sources table
  rw [List.toFinset_eq_of_perm _ _ ((h.filter _).map _)]
variable (r : Record B)
theorem insertTable (h : b ∈ r.about) : table (r::rs) b = insert (event r) (table rs b) := by
  simp [table,h]
omit [DecidableEq B] in
theorem consistent (a : Finset Event) (h : ∀ z ∈ a, z.1 = r.mission → z.2.1 = r.at → z.2.2 = r.state) :
    bad (insert (event r) a) = bad a := by
  ext k
  simp only [bad, Finset.mem_image, Finset.mem_filter, decide_eq_true_eq,
    Finset.mem_insert, event]
  constructor
  · rintro ⟨e,⟨he,z,hz,p,q,n⟩,rfl⟩
    rcases he with rfl | he <;> rcases hz with rfl | hz
    · exact (n rfl).elim
    · exact (n (h z hz p.symm q.symm).symm).elim
    · exact (n (h e he p q)).elim
    · exact ⟨e,⟨he,z,hz,p,q,n⟩,rfl⟩
  · rintro ⟨e,⟨he,z,hz,p,q,n⟩,rfl⟩
    exact ⟨e,⟨.inr he,z,.inr hz,p,q,n⟩,rfl⟩
omit [DecidableEq B] in
theorem activeInsert (a : Finset Event) (hm : r.mission ∈ ids a) (m : String) :
    m ∈ active (insert (event r) a) ↔ m ∈ ids a ∧
      (m, max (if r.mission = m then r.at else 0) (peak a m), State.started) ∈ insert (event r) a := by
  have hi : ids (insert (event r) a) = ids a := by
    rw [ids,Finset.image_insert,Finset.insert_eq_of_mem (show (event r).1 ∈ a.image Prod.fst from hm)]
    rfl
  rw [active,Finset.mem_filter,hi]
  simp only [peak,Finset.filter_insert,event]
  by_cases e : r.mission = m <;> simp [e,Finset.sup_insert]
theorem repeatFree (h : b ∈ r.about) (hm : r.mission ∈ ids (table rs b))
    (old : r.at ≤ peak (table rs b) r.mission)
    (ok : ∀ z ∈ table rs b, z.1 = r.mission → z.2.1 = r.at → z.2.2 = r.state) :
    decode (r::rs) b = decode rs b := by
  let a := table rs b
  have eq : active (insert (event r) a) = active a := by
    ext m
    rw [activeInsert r a hm, active, Finset.mem_filter, Finset.mem_insert]
    by_cases e : r.mission = m
    · subst m
      simp only [if_true,max_eq_right (show r.at ≤ peak a r.mission from old)]
      refine and_congr_right fun _ => or_iff_right_of_imp ?_
      intro z
      have ht : peak a r.mission = r.at := congrArg (fun u : Event => u.2.1) z
      obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hm
      obtain ⟨u,hu,h2⟩ := Finset.sup_mem_of_nonempty (f := fun u => u.2.1)
        (show (a.filter (·.1 = r.mission)).Nonempty from ⟨v,Finset.mem_filter.mpr ⟨hv,ev⟩⟩)
      obtain ⟨hu,h1⟩ := Finset.mem_filter.mp hu
      change u.2.1 = peak a r.mission at h2
      exact (show u = (r.mission,peak a r.mission,State.started) from
        Prod.ext h1 (Prod.ext (h2) ((ok u hu h1 (h2.trans ht)).trans (congrArg (fun w : Event => w.2.2) z).symm))) ▸ hu
    · simp [e,event,Ne.symm e]
  unfold decode sources check
  rw [insertTable _ _ _ h,consistent _ _ ok]
  split <;> simp [Except.map,eq,a]
theorem repeated (h : b ∈ r.about) (n : ℕ) :
    decode (List.replicate (n+1) r) b = decode [r] b := by
  have eq : table (List.replicate (n+1) r) b = table [r] b := by
    ext x
    simp [table,h]
  rw [decode,sources,eq]
  rfl
theorem moved (h : b ∈ r.about) (hm : r.mission ∈ ids (table rs b))
    (later : peak (table rs b) r.mission < r.at) (other : r.state ≠ .started) :
    sources (r::rs) b = (sources rs b).map (fun xs => xs.filter (· != r.mission)) := by
  let a := table rs b
  have ok : ∀ z ∈ a, z.1 = r.mission → z.2.1 = r.at → z.2.2 = r.state := by
    intro z hz h1 h2
    have le := Finset.le_sup (f := fun z : Event => z.2.1) ((Finset.mem_filter (p := fun z : Event => z.1 = r.mission)).mpr ⟨hz,h1⟩)
    exact (later.not_ge (h2 ▸ le)).elim
  have eq : active (insert (event r) a) = (active a).filter (· ≠ r.mission) := by
    ext m
    rw [activeInsert r a hm, Finset.mem_filter, active, Finset.mem_filter, Finset.mem_insert]
    by_cases e : r.mission = m
    · subst m
      simp only [if_true,max_eq_left (show peak a r.mission ≤ r.at from later.le)]
      have no : (r.mission,r.at,State.started) ∉ a := fun hz => other (ok _ hz rfl rfl).symm
      simp [event,Ne.symm other,no]
    · simp [e,Ne.symm e,event]
  unfold sources check
  rw [insertTable _ _ _ h,consistent _ _ ok]
  dsimp only [a] at *
  split
  · simp only [Except.map,eq]
    congr 1
    apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ((Finset.pairwise_sort _ _).filter _)
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).mpr
    simp
  · rfl

noncomputable def readWith (store : B → Option (Belief BenefitState)) (promised : B → Bool)
    (k : SelectionMissionField.Link B) : Except (Refusal ⊕ SelectionMissionReading.Refusal B)
      (SelectionMissionReading.Read B) := do
  let os ← (match k with | .single v => decode rs v | _ => .ok []).mapError Sum.inl
  (SelectionMissionReading.readAt store (fun _ => os) pendingReading promised k).mapError Sum.inr

noncomputable section
def reports (n : ℕ) := List.replicate n true
def q (n : ℕ) : ℝ := (3^n + 2) / (3^n + 4)
theorem evidence (n : ℕ) : evid uniform.p pendingReading (reports n) =
    (3^n + 4) / (5 * 4^n) := by
  have h (s : BenefitState) : uniform.p s * lik pendingReading (reports n) s =
      (if s.avail = .pending then 1/15 * (3/4)^n else 0) +
      (if s.avail ≠ .pending then 1/15 * (1/4)^n else 0) := by
    simp [uniform,lik,reports,pendingReading,CascadeEFE.finiteKernel]
    split <;> simp_all
  rw [evid,Finset.sum_congr rfl (fun s _ => h s),Finset.sum_add_distrib,sum_indicator,sum_indicator,
    card_pending,card_not_pending]
  norm_num
  rw [div_pow,div_pow]; field_simp; ring
theorem count (n : ℕ) (h : 0 < evid uniform.p pendingReading (reports n)) :
    belowMass (update uniform pendingReading (reports n) h) = q n := by
  have hc : (Finset.univ.filter (fun x : BenefitState => x.avail = .capability)).card = 6 := by decide
  have e (s : BenefitState) : (if s.avail = .capability then (update uniform pendingReading (reports n) h).p s else 0) =
      if s.avail = .capability then 1/15 * (1/4)^n / evid uniform.p pendingReading (reports n) else 0 := by
    by_cases k : s.avail = .capability <;> simp [k,update,post,uniform,lik,reports,pendingReading,CascadeEFE.finiteKernel]
  rw [belowMass,availMarginal,Finset.sum_congr rfl (fun s _ => e s),sum_indicator,hc,evidence,q]
  norm_num
  rw [div_pow]; field_simp; ring
theorem countMonotone : StrictMono q := by
  intro i j h
  have lt : (3:ℝ)^i < 3^j := pow_lt_pow_right₀ (by norm_num) h
  unfold q
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith
theorem numbers : q 0 = 3/5 ∧ q 1 = 5/7 ∧ q 2 = 11/13 ∧ q 3 = 29/31 ∧
    q 20 = 3486784403 / 3486784405 := by norm_num [q]
def prior (b : B) (os : List Bool) := (SelectionMissionReading.readAt (fun _ => none) (fun _ => os)
  pendingReading (fun _ => false) (.single b)).toOption.map SelectionMissionReading.Read.q
omit [DecidableEq B] in
theorem priorCount (n : ℕ) : prior b (reports n) = some (q n) := by
  cases n with
  | zero => change some (belowMass uniform) = _; rw [SelectionMissionReading.priorQ]; norm_num [q]
  | succ n =>
    have h : 0 < evid uniform.p pendingReading (reports (n+1)) := by rw [evidence]; positivity
    simp only [prior,SelectionMissionReading.readAt,Option.getD_none,Bool.false_and,Bool.false_eq_true,
      if_false,show (reports (n+1)).isEmpty = false from by simp [reports],dif_pos h,Except.toOption,
      Option.map_some,SelectionMissionReading.Read.q,Option.elim_some,count]
theorem decodedCount (h : decode rs b = .ok xs) :
    (readWith rs (fun _ => none) (fun _ => false) (.single b)).toOption.map
      SelectionMissionReading.Read.q = some (q xs.length) := by
  rw [readWith,h,onlyTrue _ _ h]
  have t := priorCount b xs.length
  unfold prior at t
  change ((SelectionMissionReading.readAt (fun _ => none) (fun _ => reports xs.length) pendingReading
    (fun _ => false) (.single b)).mapError (Sum.inr : SelectionMissionReading.Refusal B → Refusal ⊕
      SelectionMissionReading.Refusal B)).toOption.map _ = _
  rw [List.length_replicate]
  cases e : SelectionMissionReading.readAt (fun _ => none) (fun _ => reports xs.length) pendingReading
    (fun _ => false) (.single b) <;> rw [e] at t <;> exact t
namespace Example
def item (m : String) (t : ℕ) (s : State) : Record String := ⟨m,["x"],t,s⟩
def history := (List.range 10).map (fun i => item "a" i .started) ++
  (List.range 19).map (fun i => item "b" i .backlog) ++ (List.range 10).map (fun i => item "c" i .started)
theorem sample : history.length = 39 ∧ history.countP (fun e => decide (e.state = .started)) = 20 ∧
    sources history "x" = .ok ["a","c"] ∧ decode history "x" = .ok [true,true] := by
  have hb : bad (table history "x") = ∅ := by decide +kernel
  have ha : active (table history "x") = {"a","c"} := by decide +kernel
  rw [decode,sources,check,hb,Finset.sort_empty]
  simp only [List.head?_nil,Except.map,ha]
  rw [Finset.sort_insert _ (by simp; decide) (by simp),Finset.sort_singleton]
  decide +kernel
theorem last : latest [item "a" 1 .started,item "a" 2 .completed] "x" "a" = .ok (some (2,.completed)) := by
  have hb : bad ((table [item "a" 1 .started,item "a" 2 .completed] "x").filter (·.1 = "a")) = ∅ :=
    by decide +kernel
  rw [latest,check,hb,Finset.sort_empty]
  simp only [List.head?_nil,Except.map]
  have e : let a := (table [item "a" 1 .started,item "a" 2 .completed] "x").filter (·.1 = "a")
           a.filter (fun z => z.2.1 = peak a "a") = {("a",2,.completed)} := by decide +kernel
  dsimp only at e
  rw [e,Finset.toList_singleton]
  rfl
theorem pair : decode [⟨"a",["x","y"],1,.started⟩] "x" = .ok [true] ∧
    decode [⟨"a",["x","y"],1,.started⟩] "y" = .ok [true] := by decide +kernel
theorem conflict : decode [item "a" 1 .started,item "a" 1 .backlog] "x" = .error (.conflict "a" 1) ∧
    decode [item "a" 1 .backlog] "x" = .ok [] := by decide +kernel
theorem contrast : (readWith history (fun _ => none) (fun _ => false) (.single "x")).toOption.map
    SelectionMissionReading.Read.q = some (11/13) ∧
    prior "x" (reports 20) = some (3486784403 / 3486784405) := by
  exact ⟨(decodedCount history "x" sample.2.2.2).trans (congrArg some numbers.2.2.1),
    (priorCount "x" 20).trans (congrArg some numbers.2.2.2.2)⟩
open SelectionMissionReading.Example (empty absent)
open SelectionBenefitRequired.Example (ledger)
open SelectionCascadeTrial
open DarkTower.AIF PolicyPrecision
def started := [item "a" 1 .started]
def observations := SelectionMissionReading.Example.one
theorem observed (v : String) : decode started v = .ok (observations v) := by
  by_cases h : v = "x"
  · subst v; decide +kernel
  · simp [decode,sources,check,table,started,item,h,observations,SelectionMissionReading.Example.one,
      bad,active,Except.map]
def menu := SelectionMissionReading.menu empty observations pendingReading absent ledger
  (fun _ : Fin 1 => SelectionBenefitScore.policy) 1 R20Step.outerExampleRelation SelectionBenefitScore.pref
def keys : SelectionDecision.Keying menu := ⟨SelectionDecision.code,fun _ _ _ _ => rfl⟩
abbrev G := riskTwo (5/7) (11/23) (1/23) - 1/4
theorem reading : (readWith started empty absent (.single "x")).toOption.map SelectionMissionReading.Read.q =
    some (5/7) := by
  exact (decodedCount started "x" (show decode started "x" = .ok [true] by decide +kernel)).trans
    (congrArg some numbers.2.1)
theorem scoreNow : pick menu 0 = some 1 ∧ score menu 0 = some (.ok G) := by
  refine ⟨rfl,?_⟩
  have h : observations "x" = [true] := rfl
  have e : menu.reading (.inl "x") = some (update uniform pendingReading [true]
      (by rw [evid_pending]; norm_num)) := by
    simp [menu,SelectionMissionReading.menu,SelectionMissionReading.menuInputs,SelectionMissionReading.decode,
      SelectionMissionReading.readAt,empty,absent,h,evid_pending,Except.toOption]
  unfold score row
  rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
  change (menu.reading (.inl "x")).map _ = _
  rw [e,Option.map_some]
  change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
    (belowMass (update uniform pendingReading [true] (by rw [evid_pending]; norm_num))) _ _
    .focused 1 SelectionBenefitScore.pref) = _
  rw [SelectionBenefitScore.score,SelectionMissionReading.pendingQ]
theorem chosen (β : PolicyTemperature) :
    SelectionDecision.run menu keys (Habit.uniform _) β SelectionLiveInputs.Example.stop none =
      .ok (.chosen (SelectionDecision.key menu keys 0) {0} {SelectionDecision.key menu keys 0} none) := by
  classical
  have ok : Admitted menu := fun i => by fin_cases i; exact ⟨_,scoreNow.2⟩
  have lt : G < SelectionLiveInputs.Example.stop :=
    lt_trans (SelectionCandidateReading.Example.lower true) (sub_lt_self _ (by norm_num : (0 : ℝ) < 1/4))
  have win : SelectionDecision.eligible menu SelectionLiveInputs.Example.stop 0 :=
    ⟨by rw [scoreNow.1]; rfl,_,scoreNow.2,lt⟩
  have ht : SelectionDecision.tied menu keys ok (Habit.uniform _) β SelectionLiveInputs.Example.stop =
      {SelectionDecision.key menu keys 0} := by
    rw [SelectionDecision.tied, Finset.univ_unique,Finset.filter_singleton]
    rw [if_pos (show SelectionDecision.best menu ok (Habit.uniform _) β SelectionLiveInputs.Example.stop default
      from ⟨win,fun i _ => by fin_cases i; exact le_rfl⟩),Finset.image_singleton]
    rfl
  have hg : SelectionDecision.group menu keys (SelectionDecision.key menu keys 0) = {0} := by
    ext i; fin_cases i; simp [SelectionDecision.group]
  rw [SelectionDecision.run,dif_neg (by decide),dif_pos ok]
  simp [SelectionDecision.decide,show menu.field ≠ [] from List.cons_ne_nil _ _,
    show ∃ i, SelectionDecision.eligible menu SelectionLiveInputs.Example.stop i from ⟨0,win⟩,
    ht,SelectionDecision.drawAt,hg]
end Example
end
end DarkTower.WarMachine.SelectionBenefitObservations
