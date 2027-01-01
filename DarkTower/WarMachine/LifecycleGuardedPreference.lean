import DarkTower.WarMachine.LifecyclePreferenceLearning

/-!
Joe, 2026-12-27: "learned C was #2, just to add, I have been cautioned that this usually means that the machine would come to prefer what it observes, and I have said, I will deal with this when it becomes a problem."

This answers that concern for the preference term only. Our choice of
which outcomes to guard is a modelling choice. No paper derives it.
Da Costa et al. (2020) §9 p. 19 describe fixed preferences with infinitely
precise hyperpriors. Sajid, Ball, Parr and Friston (2021) pp. 47 and 49
describe learned preferences making holes attractive. Both passages were
checked by claude-67. SPM12 spm_MDP_VB_X.m lines 1132–1145 mask the update
by c > 0, as read by claude-2 and not checked since. Here a guard has a
positive weight of its own. Only the other outcomes have learned counts.
A learned observation lowers every guarded share through the denominator.
-/
namespace DarkTower.WarMachine.LifecycleGuardedPreference
open CTauClassPreference CascadeEFE
open LifecyclePreferenceLearning (Counts Drift)
open LifecycleTurnModel (SliceObservation)
open scoped Classical
noncomputable section

variable {O R : Type} [Fintype O] [Nonempty O]
local instance : Nonempty EndingClass := ⟨.focused⟩
local instance : Nonempty SliceObservation := ⟨(none,.low)⟩

structure Settings (O : Type) where
  guarded : Finset O
  fixed : ↥guarded → ℝ
  positive : ∀ x, 0 < fixed x
  base : Counts O
  initial : ∀ x : ↥guarded, fixed x = base.conc x.val ()

def settings (base : Counts O) (g : Finset O) : Settings O :=
  ⟨g,fun x => base.conc x.val (), fun x => base.pos x.val (),base,fun _ => rfl⟩

abbrev Learned (g : Settings O) := {x : O // x ∉ g.guarded}

variable (g : Settings O)

def seed : Counts (Learned g) :=
  ⟨fun x => g.base.conc x.val,fun x => g.base.pos x.val⟩

/-- The full vector used for reading C and drift. Only the learned
subtype is a count table in the state. -/
def weights (c : Counts (Learned g)) : Counts O where
  conc x _ := if h : x ∈ g.guarded then g.fixed ⟨x,h⟩ else c.conc ⟨x,h⟩ ()
  pos x _ := by split; exact g.positive _; exact c.pos _ _

omit [Fintype O] [Nonempty O] in
theorem starting : weights g (seed g) = g.base := by
  apply DarkTower.AIF.DirichletLearning.ext
  rintro x ⟨⟩
  simp only [weights,seed]
  split
  · exact g.initial _
  · rfl

def pref (c : Counts (Learned g)) := LifecyclePreferenceLearning.mass (weights g c)

theorem normalized (c : Counts (Learned g)) :
    (∀ x, 0 < pref g c x) ∧ ∑ x, pref g c x = 1 :=
  ⟨LifecyclePreferenceLearning.positive _,LifecyclePreferenceLearning.normalized _⟩

def learn (c : Counts (Learned g)) (x : O) :=
  if h : x ∈ g.guarded then c else LifecyclePreferenceLearning.add c ⟨x,h⟩

omit [Fintype O] [Nonempty O] in
theorem fixed (c : Counts (Learned g)) (x : ↥g.guarded) :
    (weights g c).conc x.val () = g.fixed x := by simp [weights,x.property]

omit [Fintype O] [Nonempty O] in
theorem cell (c : Counts (Learned g)) (x : O) (s : Learned g) :
    (learn g c x).conc s () = c.conc s () + if s.val = x then 1 else 0 := by
  unfold learn
  split
  · rename_i h
    have ne : s.val ≠ x := fun e => s.property (e.symm ▸ h)
    simp [ne]
  · simp [LifecyclePreferenceLearning.one,Subtype.ext_iff]

omit [Fintype O] [Nonempty O] in
theorem learnedStep (c : Counts (Learned g)) (s : Learned g) :
    weights g (learn g c s.val) = LifecyclePreferenceLearning.add (weights g c) s.val := by
  apply DarkTower.AIF.DirichletLearning.ext
  rintro x ⟨⟩
  rw [LifecyclePreferenceLearning.one]
  simp only [weights]
  split
  · rename_i h
    have ne : x ≠ s.val := fun e => s.property (e ▸ h)
    simp [ne]
  · exact cell g c _ _

theorem falls (c : Counts (Learned g)) (x : ↥g.guarded) (s : Learned g) :
    pref g (learn g c s.val) x.val < pref g c x.val := by
  unfold pref LifecyclePreferenceLearning.mass
  rw [fixed,fixed,learnedStep,LifecyclePreferenceLearning.next]
  exact div_lt_div_of_pos_left (g.positive x) (LifecyclePreferenceLearning.totalPos _) (by linarith)

structure Table (R : Type) (g : Settings O) where
  counts : Counts (Learned g)
  seen : Finset R
  history : List (R × O × Bool × Drift O)

def ready : Table R g := ⟨seed g,∅,[]⟩
def drift (c : Counts (Learned g)) := LifecyclePreferenceLearning.drift g.base (weights g c)

theorem zero : drift g (seed g) = ⟨fun _ => 0,0⟩ := by rw [drift,starting,LifecyclePreferenceLearning.zero]

theorem nonnegative (c : Counts (Learned g)) : 0 ≤ (drift g c).distance :=
  LifecyclePreferenceLearning.nonnegative _ _

omit [Nonempty O] in
theorem check (c : Counts (Learned g)) (r : Drift O) :
    r = drift g c ↔ (∀ x, r.change x = pref g c x - LifecyclePreferenceLearning.mass g.base x) ∧
      r.distance = ∑ x, klTerm (pref g c x) (LifecyclePreferenceLearning.mass g.base x) :=
  LifecyclePreferenceLearning.check _ _ _

/-- First occurrence wins even if a different outcome is supplied later.
A missing observation does not consume a receipt. -/
def update (t : Table R g) : Option (R × O) → Table R g
  | none => t
  | some (id,x) =>
    if id ∈ t.seen then t else
    let c := learn g t.counts x
    ⟨c,insert id t.seen,t.history ++ [(id,x,decide (x ∈ g.guarded),drift g c)]⟩

omit [Nonempty O] in
theorem recorded (t : Table R g) (id : R) (x : O) (h : id ∉ t.seen) :
    let u := update g t (some (id,x))
    id ∈ u.seen ∧ u.history = t.history ++ [(id,x,decide (x ∈ g.guarded),drift g u.counts)] ∧
    (x ∈ g.guarded → u.counts = t.counts) := by
  by_cases hx : x ∈ g.guarded <;> simp [update,h,learn,hx]

/- Compare the receipt filter with P-CL-1. Only its seen set and the
learned cells are used in this proof, never a guarded count. -/
omit [Nonempty O] in
theorem projection (t : Table R g) (u : LifecyclePreferenceLearning.Table R O) (xs : List (Option (R × O)))
    (seen : t.seen = u.seen) (eq : ∀ x : Learned g, t.counts.conc x () = u.counts.conc x.val ()) :
    let a := xs.foldl (update g) t
    let b := xs.foldl (LifecyclePreferenceLearning.update g.base) u
    a.seen = b.seen ∧ ∀ x : Learned g, a.counts.conc x () = b.counts.conc x.val () := by
  induction xs generalizing t u with
  | nil => exact ⟨seen,eq⟩
  | cons e xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    · rcases e with _|⟨id,x⟩
      · exact seen
      · by_cases h : id ∈ u.seen <;> simp [update,LifecyclePreferenceLearning.update,seen,h]
    · intro s
      rcases e with _|⟨id,x⟩
      · exact eq s
      · by_cases h : id ∈ u.seen <;> simp [update,LifecyclePreferenceLearning.update,seen,h,cell,LifecyclePreferenceLearning.one,eq]

def shadow (t : Table R g) : LifecyclePreferenceLearning.Table R O := ⟨weights g t.counts,t.seen,[]⟩

omit [Nonempty O] in
theorem agrees (t : Table R g) (xs : List (Option (R × O))) :
    let a := xs.foldl (update g) t
    let b := xs.foldl (LifecyclePreferenceLearning.update g.base) (shadow g t)
    a.seen = b.seen ∧ ∀ x : Learned g, a.counts.conc x () = b.counts.conc x.val () :=
  projection g t (shadow g t) xs rfl (fun x => by simp [shadow,weights,x.property])

omit [Nonempty O] in
theorem counts (t : Table R g) (xs : List (Option (R × O))) (s : Learned g) :
    (xs.foldl (update g) t).counts.conc s () = t.counts.conc s () +
      ((LifecyclePreferenceLearning.readings t.seen xs).map fun x => if s.val = x then (1:ℝ) else 0).sum := by
  rw [(agrees g t xs).2 s,LifecyclePreferenceLearning.counts]
  simp [shadow,weights,s.property]

omit [Nonempty O] in
theorem once (t : Table R g) (id : R) (x : O) (xs : List (Option (R × O))) (v : O) :
    let u := xs.foldl (update g) (update g t (some (id,x)))
    update g u (some (id,v)) = u := by
  have seen := (agrees g t (some (id,x) :: xs)).1
  have e := LifecyclePreferenceLearning.once g.base (shadow g t) id x xs v
  let b := xs.foldl (LifecyclePreferenceLearning.update g.base) (LifecyclePreferenceLearning.update g.base (shadow g t) (some (id,x)))
  have hb : id ∈ b.seen := by
    by_contra h
    change LifecyclePreferenceLearning.update _ b _ = b at e
    have key := congrArg LifecyclePreferenceLearning.Table.seen e
    rw [LifecyclePreferenceLearning.update,if_neg h] at key
    exact h (by rw [← key]; simp)
  have he : id ∈ (xs.foldl (update g) (update g t (some (id,x)))).seen :=
    by rw [← List.foldl_cons,seen,List.foldl_cons]; exact hb
  dsimp only
  rw [update,if_pos he]

omit [Nonempty O] in
theorem cut (t : Table R g) (xs ys : List (Option (R × O))) :
    (xs ++ ys).foldl (update g) t = ys.foldl (update g) (xs.foldl (update g) t) :=
  List.foldl_append

theorem ratio (c : Counts (Learned g)) (x : ↥g.guarded) (s : Learned g) :
    pref g c x.val / pref g c s.val = g.fixed x / c.conc s () := by
  unfold pref LifecyclePreferenceLearning.mass
  rw [fixed,show (weights g c).conc s.val () = c.conc s () by simp [weights,s.property]]
  field_simp [(LifecyclePreferenceLearning.totalPos (weights g c)).ne', (c.pos s ()).ne']

/-- As in le_learn_c, the count only grows. This compares preference
weights alone. It does not bound G or the probability of choosing work. -/
theorem neverHigher (t : Table R g) (xs : List (Option (R × O))) (x : ↥g.guarded) (s : Learned g) :
    let c := (xs.foldl (update g) t).counts
    pref g c x.val / pref g c s.val ≤ pref g t.counts x.val / pref g t.counts s.val := by
  dsimp only
  rw [ratio,ratio,counts]
  exact div_le_div_of_nonneg_left (g.positive x).le (t.counts.pos s ())
    (le_add_of_nonneg_right (List.sum_nonneg fun z hz => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      split <;> norm_num))

theorem single (t : Table R g) (e : Option (R × O)) (x : ↥g.guarded) (s : Learned g) :
    pref g (update g t e).counts x.val / pref g (update g t e).counts s.val ≤
      pref g t.counts x.val / pref g t.counts s.val :=
  neverHigher g t [e] x s

/- The extra outcome is the rejected BriefingAnswer verdict. It has no
forecast mass in the current selection model. The same weight as getting
nowhere is provisional. The working table B guards a mismatch and no result at
every cost level. A is the fully learned comparison. All fixed weights are today's shares at strength 10. -/
namespace Provisional
open LifecyclePreferenceLearning (upper lower)

def selection := settings upper {.stopTheLine}
def operatorWeight := upper.conc .stopTheLine ()
def extendedBase : Counts (Option EndingClass) where
  conc o _ := o.elim operatorWeight (fun x => upper.conc x ())
  pos o _ := by cases o <;> exact upper.pos _ _
def extended := settings extendedBase {none,some .stopTheLine}
def moves (guarded : Finset SliceObservation) := settings lower guarded
def A := moves ∅
def B := moves (Finset.univ.filter fun x => x.1 = some .recordedMismatch ∨ x.1 = none)
end Provisional

open Provisional
def guarded (g : Settings O) := g.guarded
/-- One pair of tables for the machine. A move updates only the lower
table immediately. Closing the click updates only the upper table. -/
def machine (guardedMoves : Finset SliceObservation) : Table R selection × Table R (moves guardedMoves) :=
  (ready _,ready _)
def move (t : Table R selection × Table R g) (e : Option (R × O)) :=
  (t.1,update g t.2 e)
def close (t : Table R selection × Table R g) (e : Option (R × EndingClass)) :=
  (update selection t.1 e,t.2)

omit [Nonempty O] in
theorem timing (t : Table R selection × Table R g) (xs : List (Option (R × O)))
    (e : Option (R × EndingClass)) :
    close g (xs.foldl (move g) t) e = (update selection t.1 e,xs.foldl (update g) t.2) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => exact ih (move g t a)

theorem upperStart :
    LifecyclePreferenceLearning.preference (weights selection (seed selection)) =
      SelectionFeasibility.preference := by
  rw [starting]
  exact LifecyclePreferenceLearning.upperStart.2

theorem lowerStart (d : Finset SliceObservation) :
    LifecyclePreferenceLearning.hole (weights (moves d) (seed (moves d))) =
      LifecycleFirstStep.Defaults.provisional.preference := by
  rw [starting]
  exact LifecyclePreferenceLearning.lowerStart.2

theorem sameScores (d : Finset SliceObservation) (p q : ℝ) (e : EndingClass) (b : Bool) (n : ℕ)
    (f : R20Step.Target → SelectionGOverCascades.SelectionFacts) (v : LifecycleFirstStep.Defaults) :
    let C := LifecyclePreferenceLearning.preference (weights selection (seed selection))
    let H := LifecyclePreferenceLearning.hole (weights (moves d) (seed (moves d)))
    SelectionFeasibility.score C p q e b n =
      SelectionFeasibility.score SelectionFeasibility.preference p q e b n ∧
    SelectionLiveInputs.stopScore f 1 C = .ok SelectionFeasibility.stop ∧
    LifecycleFirstStep.base {v with preference := H} =
      LifecycleFirstStep.base {v with preference := LifecycleFirstStep.Defaults.provisional.preference} := by
  dsimp only
  rw [starting,starting]
  exact LifecyclePreferenceLearning.sameScores p q e b n f v

theorem guardedFailure (c : Counts (Learned selection)) :
    learn selection c .stopTheLine = c := by simp [learn,selection,settings]

theorem readings (c : Counts (Learned B)) (k : LifecycleTurn.CostBucket) :
    learn B c (some .recordedMismatch,k) = c ∧
    (none,k) ∈ guarded B ∧ (none,k) ∉ guarded A ∧ (some .recordedMismatch,k) ∉ guarded A := by
  simp [learn,guarded,A,B,moves,settings]

omit [Fintype O] [Nonempty O] in
theorem repeats (x : O) (h : x ∈ guarded g) (n : ℕ) :
    (List.replicate n x).foldl (learn g) (seed g) = seed g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,learn,dif_pos (show x ∈ g.guarded from h),ih]

theorem noResult (c : Counts (Learned A)) (d : Counts (Learned B)) (k : LifecycleTurn.CostBucket) :
    weights A (learn A c (none,k)) = LifecyclePreferenceLearning.add (weights A c) (none,k) ∧
    weights B (learn B d (none,k)) = weights B d :=
  ⟨learnedStep A c ⟨(none,k),(readings d k).2.2.1⟩,
   by rw [learn,dif_pos (show (none,k) ∈ B.guarded from (readings d k).2.1)]⟩

theorem passing (c : Counts (Learned B)) (k : LifecycleTurn.CostBucket) :
    weights B (learn B c (some .passingWitness,k)) =
      LifecyclePreferenceLearning.add (weights B c) (some .passingWitness,k) :=
  learnedStep B c ⟨_,by simp [B,moves,settings]⟩

theorem unguarded (c : Counts (Learned A)) (x : SliceObservation) :
    weights A (learn A c x) = LifecyclePreferenceLearning.add (weights A c) x :=
  learnedStep A c ⟨x,by simp [A,moves,settings]⟩

theorem repeatA (x : SliceObservation) (n : ℕ) :
    weights A ((List.replicate n x).foldl (learn A) (seed A)) =
      LifecyclePreferenceLearning.times LifecyclePreferenceLearning.lower x n := by
  unfold LifecyclePreferenceLearning.times
  rw [← show weights A (seed A) = LifecyclePreferenceLearning.lower from starting A]
  generalize seed A = c
  induction List.replicate n x generalizing c with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,List.foldl_cons,ih,unguarded]

open LifecyclePreferenceLearning.Example (retry wait)

theorem failureTables (n : ℕ) :
    weights selection ((List.replicate n .stopTheLine).foldl (learn selection) (seed selection)) =
      LifecyclePreferenceLearning.upper ∧
    weights B ((List.replicate n LifecyclePreferenceLearning.Example.mismatch).foldl (learn B) (seed B)) =
      LifecyclePreferenceLearning.lower := by
  rw [repeats selection _ (by simp [guarded,selection,settings]),repeats B _
    (by simp [guarded,B,moves,settings,LifecyclePreferenceLearning.Example.mismatch]),starting,starting]
  exact ⟨rfl,rfl⟩

theorem firstFailure :
    wait 0 < retry 0 ∧ retry 1 < wait 1 :=
  LifecyclePreferenceLearning.Example.firstFailure.2.2

/-- The guarded cases repeat the original comparison at the fixed beliefs. -/
theorem guardedOrder (n : ℕ) :
    let u := weights selection ((List.replicate n .stopTheLine).foldl (learn selection) (seed selection))
    let h := weights B ((List.replicate n LifecyclePreferenceLearning.Example.mismatch).foldl (learn B) (seed B))
    (-Real.log (LifecyclePreferenceLearning.mass u .notYetEvaluated)) <
      SelectionLumped.value (SelectionFeasibility.score (LifecyclePreferenceLearning.preference u)
        (2/11) (3/5) .notYetEvaluated true 1) ∧
      -Real.log (LifecyclePreferenceLearning.mass h LifecyclePreferenceLearning.Example.idle) < retry 0 := by
  dsimp only
  rw [(failureTables n).1,(failureTables n).2]
  exact ⟨LifecyclePreferenceLearning.Example.firstFailure.1,firstFailure.1⟩

/-- With no operator outcome in the forecast the sixth cell only changes
the normalizer. A model predicting the operator verdict would be needed
before its weight could distinguish any two choices. -/
def extend (c : Counts (Learned selection)) :
    Counts (Learned extended) :=
  let f : Learned extended → Learned selection := fun x => ⟨x.val.get (by
    rcases x with ⟨_ | e,h⟩
    · simp [extended,settings] at h
    · rfl),by
      rcases x with ⟨_ | e,h⟩
      · simp [extended,settings] at h
      · simp [extended,settings] at h
        simp [selection,settings,h]⟩
  ⟨fun x => c.conc (f x),fun x => c.pos (f x)⟩

def scale (c : Counts (Learned selection)) :=
  (LifecyclePreferenceLearning.total (weights selection c) + operatorWeight) /
    LifecyclePreferenceLearning.total (weights selection c)

theorem sameWeight (c : Counts (Learned selection)) (e : EndingClass) :
    (weights extended (extend c)).conc (some e) () = (weights selection c).conc e () := by
  by_cases h : e = .stopTheLine
  · subst e; simp [weights,extended,selection,settings,extendedBase]
  · simp [weights,extended,selection,settings,extend,h]

theorem scaled (c : Counts (Learned selection)) (e : EndingClass) :
    pref extended (extend c) (some e) = pref selection c e / scale c := by
  have t : LifecyclePreferenceLearning.total (weights extended (extend c)) =
      operatorWeight + LifecyclePreferenceLearning.total (weights selection c) := by
    unfold LifecyclePreferenceLearning.total
    rw [Fintype.sum_option]
    simp only [sameWeight]
    rw [fixed extended _ ⟨none,by simp [extended,settings]⟩]
    rfl
  unfold pref LifecyclePreferenceLearning.mass scale
  rw [t,sameWeight,add_comm operatorWeight]
  field_simp [(LifecyclePreferenceLearning.totalPos (weights selection c)).ne']

theorem shift (c : Counts (Learned selection)) (p : EndingClass → ℝ)
    (sum : ∑ e, p e = 1) :
    ∑ e : Option EndingClass, klTerm (e.elim 0 p) (pref extended (extend c) e) =
      (∑ e, klTerm (p e) (pref selection c e)) + Real.log (scale c) := by
  have pos : 0 < scale c := by
    have h := LifecyclePreferenceLearning.totalPos (weights selection c)
    exact div_pos (add_pos h (LifecyclePreferenceLearning.upper.pos _ _)) h
  have term (e : EndingClass) : klTerm (p e) (pref extended (extend c) (some e)) =
      klTerm (p e) (pref selection c e) + p e * Real.log (scale c) := by
    rw [scaled]
    by_cases h : p e = 0
    · simp [h,klTerm]
    have a := (normalized selection c).1 e
    rw [klTerm,klTerm,if_neg h,if_neg h,show p e / (pref selection c e / scale c) = p e / pref selection c e * scale c by field_simp,
      Real.log_mul (div_ne_zero h a.ne') pos.ne']
    ring
  rw [Fintype.sum_option]
  simp only [Option.elim_none,Option.elim_some,zero_mass_term,zero_add,term,
    Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul]

open SelectionLumped (ClassKey classScore choose classes value winners fault)

def C (c : Counts (Learned selection)) :=
  LifecyclePreferenceLearning.preference (weights selection c)
def earlier (c : Counts (Learned selection)) :=
  -Real.log (pref selection c .notYetEvaluated)
def later (c : Counts (Learned selection)) :=
  -Real.log (pref extended (extend c) (some .notYetEvaluated))

def score (c : Counts (Learned selection)) (k : ClassKey) :
    SelectionMissionChoice.Score :=
  (SelectionLumped.termsOf k.1 k.2).map fun (p,n) =>
    .ok ((∑ e : Option EndingClass, klTerm (e.elim 0 p) (pref extended (extend c) e)) - n)

theorem scoreShift (c : Counts (Learned selection)) (k : ClassKey) :
    score c k = (classScore (C c) k).map (Except.map fun g => g + Real.log (scale c)) := by
  rcases k with ⟨_ | ⟨q,e,b,n⟩,p⟩
  · rfl
  · have pos : ∀ d, SelectionFeasibility.forecast p q e b d ≠ 0 → 0 < (C c 0).mass () d :=
      fun d _ => (normalized selection c).1 d
    simp only [score,classScore,SelectionLumped.evaluate,SelectionLumped.termsOf,Option.map_some,
      SelectionLumped.assess,if_pos pos,Except.map,shift c _ (SelectionFeasibility.forecastOne p q e b)]
    congr 2
    rw [show (C c 0).mass () = pref selection c from rfl]
    ring

theorem stopScore (c : Counts (Learned selection))
    (f : R20Step.Target → SelectionGOverCascades.SelectionFacts) :
    SelectionLiveInputs.stopScore f 1 (C c) = .ok (earlier c) := by
  rw [SelectionLiveInputs.stopOne,if_pos (show 0 < (C c 0).mass () .notYetEvaluated from
    (normalized selection c).1 _)]
  rfl

theorem stopShift (c : Counts (Learned selection)) :
    later c = earlier c + Real.log (scale c) := by
  have t := LifecyclePreferenceLearning.totalPos (weights selection c)
  have a : 0 < scale c := div_pos (add_pos t (LifecyclePreferenceLearning.upper.pos _ _)) t
  rw [later,earlier,scaled,Real.log_div ((normalized selection c).1 _).ne' a.ne']
  ring

theorem sameChoice (c : Counts (Learned selection)) {n : ℕ}
    (keys : Fin n → ClassKey) (a : Fin n → SelectionDecision.Alternative)
    (empty : Bool) (draw : Option SelectionDraw.Draw) :
    choose keys (score c) a empty (later c) draw =
      choose keys (classScore (C c)) a empty (earlier c) draw := by
  have faults (i : Fin n) : fault (score c (keys i)) i = fault (classScore (C c) (keys i)) i := by
    rw [scoreShift]
    cases classScore (C c) (keys i) with
    | none => rfl
    | some x => cases x <;> rfl
  unfold SelectionLumped.choose
  simp only [faults]
  split
  · rfl
  split
  · rfl
  rename_i clean
  have eq (k : ClassKey) (hk : k ∈ classes keys) : value (score c k) =
      value (classScore (C c) k) + Real.log (scale c) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    have ok : ¬ (fault (classScore (C c) (keys i)) i).isSome := fun he =>
      clean ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    rw [scoreShift]
    cases h : classScore (C c) (keys i) with
    | none => simp [h,fault] at ok
    | some x =>
      cases x with
      | error e => simp [h,fault] at ok
      | ok g => rfl
  have active : (classes keys).filter (fun k => value (score c k) < later c) =
      (classes keys).filter (fun k => value (classScore (C c) k) < earlier c) := by
    ext k
    simp only [Finset.mem_filter]
    refine and_congr_right fun h => ?_
    rw [eq k h,stopShift,add_lt_add_iff_right]
  have win : winners keys (score c) (later c) = winners keys (classScore (C c)) (earlier c) := by
    unfold winners
    dsimp only
    rw [active]
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine and_congr_right fun h => ?_
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [eq _ h.1,eq _ hj.1,add_le_add_iff_right]
  rw [active,win]

end
end DarkTower.WarMachine.LifecycleGuardedPreference
