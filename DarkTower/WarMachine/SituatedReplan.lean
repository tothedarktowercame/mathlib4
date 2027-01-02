import DarkTower.WarMachine.SituatedPlanFuel
import DarkTower.WarMachine.SituatedRetyping

/-! A choice with caller fuel. The length of a run never pays for a
comparison. With no caller bound the earlier whole-set comparison is
available for comparison with the worked traces. A bounded decision
carries the scan itself, including the exit at an unfinished comparison. -/
namespace DarkTower.WarMachine.SituatedReplan
open LifecycleClick (Action SavedOn ViewOn)
open LifecyclePatternInput (FittedPattern)
open SituatedPlanFuel (Decision)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {T : ℕ} (ht : 2 ≤ T) (c : ViewOn V) (s : SavedOn V) (ps : List (FittedPattern V))

def decideMove (fuel : ℕ) (chances : Option (SituatedChancesChoice.Source V) := none) :=
  if SituatedRetyping.special c s then SituatedRetyping.resolve ht c s ps fuel chances
  else SituatedPlanFuel.decideMove ht c s ps fuel chances

theorem heldOnly (fuel : ℕ) (h : (decideMove ht c s ps fuel).move = .heldAlready) :
    LifecycleClick.delivered s = true := by
  unfold decideMove at h
  split at h
  · exact SituatedRetyping.heldOnly _ _ _ _ _ h
  · cases e : LifecycleClick.delivered s
    · simp only [SituatedPlanFuel.decideMove,e,Bool.false_eq_true,if_false] at h
      unfold SituatedPlanFuel.resolve at h
      split at h
      · contradiction
      unfold SituatedPlanFuel.decide at h
      simp only [Option.map_none,SituatedPlanFuel.exitForNone] at h
      split at h
      · simp only [SituatedPlanFuel.Decision.move,SituatedPlanFuel.completeMove] at h
        split_ifs at h
      · cases he : SituatedPlanFuel.exit c s <;> simp [he,SituatedPlanFuel.Decision.move,
          SituatedPlanFuel.Exit.move] at h
    · rfl

/-- Only the caller supplies a finite fuel number. The old full-set
calculation has no finite allowance. -/
def compare (fuel : Option ℕ) (chances : Option (SituatedChancesChoice.Source V) := none) :
    SituatedMove.Result × Option (Decision T) :=
  match fuel with
  | none => (SituatedMove.decideMove c s ps ht chances,none)
  | some fuel =>
    let d := decideMove ht c s ps fuel chances
    (d.move,some d)

theorem compareAtToday (fuel : Option ℕ) :
    compare ht c s ps fuel (some (fun l => SituatedChancesChoice.today l s)) =
      compare ht c s ps fuel := by
  cases fuel with
  | none => simp only [compare, SituatedMove.decideMoveAtToday]
  | some n =>
    simp only [compare, decideMove, SituatedRetyping.resolveAtToday, SituatedPlanFuel.decideMoveAtToday]

def Enough (fuel : ℕ) :=
  ¬ SituatedRetyping.special c s ∧ ∀ l, SituatedMove.catalogue c s ps = .inr l → SituatedPlanFuel.count (T := T) c l s ≤ fuel

theorem sufficient (fuel : ℕ) (h : Enough (T := T) c s ps fuel) :
    (compare ht c s ps (some fuel)).1 = (compare ht c s ps none).1 := by
  simp only [compare,decideMove,if_neg h.1]
  exact SituatedPlanFuel.enough ht c s ps fuel h.2

theorem noScan (old : ¬SituatedRetyping.special c s) (fuel : ℕ) (openRow : LifecycleClick.delivered s = false)
    (id : String) (key : String × String)
    (missing : SituatedMove.catalogue c s ps = .inl (id,key)) :
    decideMove ht c s ps fuel = .missingPattern id key := by
  rw [decideMove,if_neg old,SituatedPlanFuel.decideMove,if_neg (by simp [openRow])]
  suffices ∀ (u : SituatedMove.Name ⊕ LifecycleFirstFit.Catalogue V)
      (ok : ∀ l, u = .inr l → SituatedFitRow.InHand c l s), u = .inl (id,key) →
      SituatedPlanFuel.resolve ht c s fuel u ok = .missingPattern id key from this _ _ missing
  intro u ok e
  subst u
  rfl

theorem atBound (old : ¬SituatedRetyping.special c s) (fuel : ℕ) (l : LifecycleFirstFit.Catalogue V)
    (openRow : LifecycleClick.delivered s = false) (found : SituatedMove.catalogue c s ps = .inr l)
    (short : fuel < SituatedPlanFuel.count (T := T) c l s) :
    (decideMove ht c s ps fuel).move = (SituatedPlanFuel.exit c s).move ∧
    (decideMove ht c s ps fuel).record =
      some (SituatedPlanFuel.scan ht c l s (SituatedMove.inHand c s ps l found) fuel) :=
  by rw [decideMove,if_neg old]; exact SituatedPlanFuel.short ht c l s ps fuel openRow found short

theorem returnedAtBound (old : ¬SituatedRetyping.special c s) (fuel : ℕ) (l : LifecycleFirstFit.Catalogue V)
    (openRow : LifecycleClick.delivered s = false) (found : SituatedMove.catalogue c s ps = .inr l)
    (short : fuel < SituatedPlanFuel.count (T := T) c l s) (idle : SituatedHandOver.attempts c s = ∅) :
    (decideMove ht c s ps fuel).move = .returned (SituatedMove.reasons s) ∧
    ∀ r ∈ s.mission.rows, r.scope = .inScope → ¬ LifecycleClick.settled s r →
      (r.hole.id, SituatedMove.why s r) ∈ SituatedMove.reasons s ∧
      ∀ d ∈ SituatedMove.why s r, SituatedMove.trueOf s r d := by
  refine ⟨?_,fun r hr scope openR => ⟨(SituatedMove.openRows _ _ _).mpr ⟨r,hr,scope,openR,rfl,rfl⟩,
    fun d hd => (SituatedMove.trueWhy _ _ _).mp hd⟩⟩
  rw [(atBound ht c s ps old fuel l openRow found short).1,
    (SituatedPlanFuel.exitReturn c s).mpr idle]
  rfl

/-- A return, including an exhausted one, names the row even when its
ordinary list of causes is empty. The scan is kept in either case. -/
theorem namedReturn (fuel : ℕ) (ds : LifecycleClick.ReturnReasons)
    (h : (decideMove ht c s ps fuel).move = .returned ds) :
    ds = SituatedMove.reasons s ∧ (decideMove ht c s ps fuel).record.isSome = true := by
  have bound (he : (SituatedPlanFuel.exit c s).move = .returned ds) :
      ds = SituatedMove.reasons s := by
    unfold SituatedPlanFuel.exit at he
    split at he
    · split at he
      · contradiction
      · exact (SituatedMove.Result.returned.inj he).symm
    · exact (SituatedMove.Result.returned.inj he).symm
  have no : LifecycleClick.delivered s = false := by
    cases e : LifecycleClick.delivered s
    · rfl
    · simp [decideMove,SituatedPlanFuel.decideMove,e,Decision.move,SituatedRetyping.resolve] at h
  by_cases active : SituatedRetyping.special c s
  · rw [decideMove,if_pos active,SituatedRetyping.resolve,if_neg (by simp [no])] at h ⊢
    cases e : SituatedRetyping.catalogue c s ps with
    | inl => simp [e,Decision.move] at h
    | inr l =>
      simp only [e,SituatedRetyping.decide,Option.map_none] at h ⊢
      by_cases done : (SituatedRetyping.scan ht c s ps l fuel).result.scan.left = []
      · rw [dif_pos done] at h ⊢
        simp only [Decision.move,SituatedRetyping.pick] at h
        split at h
        · exact ⟨(SituatedMove.Result.returned.inj h).symm,rfl⟩
        · contradiction
      · rw [dif_neg done] at h ⊢
        exact ⟨bound h,rfl⟩
  rw [decideMove,if_neg active] at h ⊢
  rw [SituatedPlanFuel.decideMove,if_neg (by simp [no])] at h ⊢
  suffices ∀ (u : SituatedMove.Name ⊕ LifecycleFirstFit.Catalogue V)
      (ok : ∀ l, u = .inr l → SituatedFitRow.InHand c l s),
      (SituatedPlanFuel.resolve ht c s fuel u ok).move = .returned ds →
      ds = SituatedMove.reasons s ∧ (SituatedPlanFuel.resolve ht c s fuel u ok).record.isSome = true
    from this _ _ h
  intro u ok e
  cases u with
  | inl => contradiction
  | inr l =>
    simp only [SituatedPlanFuel.resolve,SituatedPlanFuel.decide,Option.map_none] at e ⊢
    by_cases done : (SituatedPlanFuel.scan ht c l s (ok l rfl) fuel).result.scan.left = []
    · rw [dif_pos done] at e ⊢
      simp only [Decision.move,SituatedPlanFuel.completeMove,no,Bool.false_eq_true,if_false] at e
      split at e
      · exact ⟨(SituatedMove.Result.returned.inj e).symm,rfl⟩
      · contradiction
    · rw [dif_neg done] at e ⊢
      exact ⟨bound e,rfl⟩

theorem offered (fuel : ℕ) (a : Action) (p : List (Option Action)) (b : List Action)
    (h : (decideMove ht c s ps fuel).move = .act a p b) :
    a ≠ .stop ∧ (a ∈ SituatedRetyping.menu c s ps ∨ a ∈ SituatedNextMove.planMenu c s) := by
  by_cases active : SituatedRetyping.special c s
  · rw [decideMove,if_pos active] at h
    exact SituatedRetyping.offered _ _ _ _ _ _ _ _ h
  have ordinary : a ≠ .stop ∧ a ∈ SituatedNextMove.planMenu c s := by
    by_cases enough : Enough (T := T) c s ps fuel
    · exact SituatedMove.offered _ _ _ _ _ _ _ ((sufficient ht c s ps fuel enough).symm.trans h)
    have enough : ¬ ∀ l, SituatedMove.catalogue c s ps = .inr l → SituatedPlanFuel.count (T := T) c l s ≤ fuel := fun he => enough ⟨active,he⟩
    push Not at enough
    obtain ⟨l,found,short⟩ := enough
    have openRow : LifecycleClick.delivered s = false := by
      cases e : LifecycleClick.delivered s
      · rfl
      · simp [decideMove,active,SituatedPlanFuel.decideMove,e,Decision.move] at h
    rw [(atBound ht c s ps active fuel l openRow found short).1] at h
    cases hwork : SituatedPlanFuel.exit c s with
    | returned => rw [hwork] at h; contradiction
    | attempt id ties =>
      rw [hwork] at h
      cases h
      have work : (SituatedHandOver.attempts c s).Nonempty := by
        by_contra empty
        rw [(SituatedPlanFuel.exitReturn _ _).mpr (Finset.not_nonempty_iff_eq_empty.mp empty)] at hwork
        contradiction
      obtain ⟨j,e,_,m⟩ := SituatedPlanFuel.exitAttempt c s work
      rw [hwork] at e
      cases e
      exact ⟨by simp,Finset.mem_union_left _ m⟩
  exact ⟨ordinary.1,.inr ordinary.2⟩

end
end DarkTower.WarMachine.SituatedReplan
