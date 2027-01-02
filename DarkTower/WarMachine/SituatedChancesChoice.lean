import DarkTower.WarMachine.SituatedChancesChoiceCore
import DarkTower.WarMachine.WholeClickQuotedLemma

namespace DarkTower.WarMachine.SituatedChancesChoice

open DarkTower.AIF DarkTower.AIF.CascadeBuild
open LifecycleClick (Action ViewOn SavedOn actions delivered)
open LifecycleFirstFit (Catalogue)
open LifecycleFirstStep.Defaults (provisional)
open SituatedTypingChoice.Forecast (pass passing)
open scoped Classical
noncomputable section

namespace QuotedExample

open WholeClick.SplitExample (picks askOne divideOne pickOK asking predictionAfter)
open WholeClick.SplitExample.Quoted (onList view narrowPattern firstNote onlyFit canDivide)
open LifecycleSplit.Example.Refusal (parent)

private abbrev cat : Catalogue Bool := []
private abbrev four : 2 ≤ 4 := by decide
private abbrev facts := onlyFit onList [narrowPattern] (by rw [firstNote]) (.inl rfl)
private theorem rows : onList.mission.rows = [parent] := by rw [firstNote]; rfl
private theorem free : SituatedHandOver.free onList := by
  simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]
private theorem extra : SituatedNextMove.extra view onList = [Sum.inl narrowPattern.rowId] := by
  rw [SituatedNextMove.extra,rows]
  simp only [List.flatMap_cons,if_pos canDivide,List.flatMap_nil,List.append_nil]; rfl

private theorem requested : SituatedFitRow.requests view onList = {narrowPattern.rowId} :=
  facts.2.2.2.2.2.1

theorem near :
    winners view cat onList (today cat onList) four =
      {some (.fitRow "initial"), some (.askSplit "initial")} := by
  let hand := SituatedMove.inHand view onList [narrowPattern] cat facts.2.2.2.1
  rw [(asToday view cat onList four hand).1]
  have fresh : SituatedSplitRow.typingChance onList narrowPattern.rowId = SituatedHandOver.added := by
    change SituatedSplitRow.typingChance onList "initial" = _
    rw [facts.2.2.2.2.2.2.1]
    norm_num [SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]
  have tied := asking view onList narrowPattern facts.2.2.2.2.1 free fresh facts.2.2.1
  rw [SituatedNextMove.winners,if_neg (by simp [extra])]
  unfold SituatedSplitRow.trial
  let take := fun (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate Bool)) =>
    (SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList
      (SituatedSplitRow.prediction view onList cat rs ps)
      (SituatedSplitRow.allowed view onList cat rs ps) four)).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction cat rs ps))
  change take (SituatedFitRow.requests view onList) (SituatedNextMove.extra view onList).toFinset = _
  rw [requested,extra]
  rw [show [Sum.inl narrowPattern.rowId].toFinset =
    ({Sum.inl narrowPattern.rowId} : Finset (SituatedSplitRow.Candidate Bool)) by simp]
  change (SituatedNextMove.tied onList four
    (SituatedFitRow.buildTrial onList (WholeClick.SplitExample.pickDist view onList narrowPattern)
      (pickOK view onList narrowPattern) four)).image _ = _
  rw [tied,Finset.image_insert,Finset.image_singleton]
  rfl


open DarkTower.AIF.CascadeBuild
open SituatedNoReturn (B preserves visibleCost)
open SituatedSplitRow (Candidate)
open WholeClick.SplitExample (two oneRowOnly tiedAt endCost)

private def lesser : Chances cat :=
  { today cat onList with request := fun _ => ⟨0, by norm_num⟩ }
private abbrev reduced := onSave cat onList lesser
private abbrev lowered :=
  splitPrediction view cat onList reduced {narrowPattern.rowId} {Sum.inl narrowPattern.rowId}

private theorem stillFill : reduced.fill = (today cat onList).fill := by
  funext i
  simp [onSave,lesser]

private theorem noAttempts : attempts view cat onList reduced = ∅ := by
  rw [attempts,stillFill]
  exact facts.2.2.2.2.1

private theorem pickIdle
    (d : B (picks narrowPattern)) (y z : Finset Bool)
    (hp : d.phase ≠ .justHanded ∨ d.squares = ∅) :
    (lowered).mass d y z = if z = y then 1 else 0 := by
  rcases hp with a|a
  · simp [lowered,splitPrediction,ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,a]
  · simp [lowered,splitPrediction,ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,SituatedSplitRow.active,noAttempts,a,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.contextFree _ _ free]

private theorem pickPos (d : B (picks narrowPattern)) (y z : Finset Bool)
    (hp : 0 < lowered.mass d y z) : y ⊆ z := by
  let ps : Finset (Candidate Bool) := {Sum.inl narrowPattern.rowId}
  have simple : SituatedSplitRow.simple onList (SituatedSplitRow.choices cat {narrowPattern.rowId} ps d) := by
    refine ⟨free, ?_⟩
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    have e := Finset.mem_singleton.mp i.property
    rw [e]
    trivial
  simp only [lowered,splitPrediction,noAttempts,Finset.empty_sdiff] at hp
  split at hp
  · exact preserves _ _ _ _ _ _ _ _ _ _ hp
  · by_contra bad
    apply lt_irrefl (0:ℝ)
    apply hp.trans_le
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro gains _
    have zero :
        (ordinary cat onList reduced {narrowPattern.rowId} ∅).mass
          (SituatedSplitRow.project cat {narrowPattern.rowId} ps d) (y ∪ Finset.univ.biUnion gains) z = 0 := by
      apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
      apply le_of_not_gt
      intro hit
      exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
    rw [zero,mul_zero]

private theorem ordinaryDist
    (k : SituatedFitRow.Entry cat {narrowPattern.rowId}) (z : Finset Bool) :
    predictionAfter (lowered) (.inl k) z =
    SituatedTypingChoice.Forecast.mix
      ((entryChance cat reduced {narrowPattern.rowId} k).val) ∅
      (SituatedFitRow.yields cat onList {narrowPattern.rowId} k) z := by
  simp [predictionAfter,lowered,splitPrediction,SituatedSplitRow.active,
    ordinary,SituatedSplitRow.project,
    SituatedHandOver.predict,SituatedHandOver.units,CascadeBuild.step,start,noAttempts,SituatedHandOver.contextFree _ _ free]
  rw [show ({x : SituatedFitRow.Entry cat {narrowPattern.rowId} | x = k} : Finset _) = {k} by ext; simp]
  rw [Finset.image_singleton,SituatedHandOver.one]
  rfl

private theorem splitDist (z : Finset Bool) :
    predictionAfter (lowered) (divideOne narrowPattern) z =
      candidateMass view cat onList reduced (.inl narrowPattern.rowId) z := by
  simp [predictionAfter,lowered,splitPrediction,SituatedSplitRow.active,
    ordinary,SituatedSplitRow.project,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    divideOne,CascadeBuild.step,start,noAttempts,SituatedHandOver.contextFree _ _ free,SituatedSplitRow.simple,free,SituatedSplitRow.choices,SituatedSplitRow.active]
  have eq : (default : ↥({Sum.inl narrowPattern.rowId} : Finset (Candidate Bool))) =
      ⟨.inl narrowPattern.rowId,by simp⟩ := Subsingleton.elim _ _
  rw [if_pos eq]
  let ix := ({i ∈ ({Sum.inl narrowPattern.rowId} : Finset (Candidate Bool)).attach | Sum.inr i ∈
      ({divideOne narrowPattern} : Finset (picks narrowPattern))})
  have one (i j : ↥ix) : i = j := by
    apply Subtype.ext
    apply Subsingleton.elim
  let k : ↥ix := ⟨⟨.inl narrowPattern.rowId,by simp⟩,by simp [ix,divideOne]⟩
  have union (x : ↥ix → Finset Bool) (i : ↥ix) : Finset.univ.biUnion x = x i := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => (one j i) ▸ h,fun h => ⟨i,h⟩⟩
  rw [Finset.sum_eq_single (fun _ => z)]
  · have u : Finset.univ.biUnion (fun _ : ↥ix => z) = z := union _ k
    split
    case isFalse h => exact (h u.symm).elim
    change (∏ x : ↥ix, candidateMass view cat onList reduced x.val.val z) = _
    rw [Finset.prod_eq_single k]
    · intro i _ h; exact (h (one i k)).elim
    · simp
  · intro x _ ne
    have neq : z ≠ Finset.univ.biUnion x := by
      intro h
      apply ne
      funext i
      exact (union x i).symm.trans h.symm
    split
    · rename_i h; exact (neq h).elim
    · rfl
  · simp

private theorem loweredCost :
    endCost (SituatedMissionTrial.wanted onList) (predictionAfter lowered (divideOne narrowPattern)) <
      endCost (SituatedMissionTrial.wanted onList) (predictionAfter lowered (askOne narrowPattern)) := by
  have wanted := facts.2.2.2.2.2.2.2
  have goal : onList.mission.wantOf "initial" = {true} := by rw [firstNote]; rfl
  have here : narrowPattern.rowId ∈ onList.mission.rows.map (·.hole.id) := by
    rw [rows]; decide
  have zero (z : Finset Bool) :
      predictionAfter lowered (askOne narrowPattern) z = if z = ∅ then 1 else 0 := by
    rw [askOne,ordinaryDist]
    simp only [entryChance,Sum.elim_inr,reduced,onSave,if_pos here,lesser,
      Subtype.coe_mk,SituatedTypingChoice.Forecast.mix,sub_zero,ite_self,add_zero]
  have quarter (z : Finset Bool) :
      predictionAfter lowered (divideOne narrowPattern) z =
        SituatedTypingChoice.Forecast.mix (1/4) ∅ {true} z := by
    rw [splitDist]
    change SituatedTypingChoice.Forecast.mix (reduced.question narrowPattern.rowId).val ∅
      (onList.mission.wantOf "initial") z = _
    have q : (reduced.question narrowPattern.rowId).val = (1/4 : ℝ) := by
      change SituatedHandOver.added = _
      exact SituatedTypingChoice.Forecast.fresh
    rw [q,goal]
  rw [wanted]
  have all : (Finset.univ : Finset (Finset Bool)) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost visibleCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_pair (by decide +kernel)]
  simp only [zero,quarter]
  norm_num [SituatedTypingChoice.Forecast.mix,factWeight,factBase,
    show (∅ : Finset Bool) ≠ {true} by decide,
    show ({true} : Finset Bool) ≠ ∅ by decide,
    show ({false} : Finset Bool) ≠ ∅ by decide,
    show ({false} : Finset Bool) ≠ {true} by decide,
    show ({true,false} : Finset Bool) ≠ ∅ by decide,
    show ({true,false} : Finset Bool) ≠ {true} by decide]
  have a : Real.log (3/4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have b : Real.log (1/12) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

theorem changes :
    winners view cat onList lesser four = {some (.askSplit "initial")} := by
  let g := pickOK view onList narrowPattern
  let i := divideOne narrowPattern
  have empty : g ∅ ∅ := by simp [g,pickOK,SituatedSplitRow.allowed]
  have one (k : picks narrowPattern) : g {k} ∅ := by
    rcases two narrowPattern k with rfl|rfl
    · simp [g,pickOK,SituatedSplitRow.allowed,askOne]
    · simp [g,pickOK,SituatedSplitRow.allowed,divideOne,SituatedSplitRow.readyEntry]
  have cmp (k : picks narrowPattern) := tiedAt lowered pickIdle onList g empty one
    (oneRowOnly view onList narrowPattern) pickPos facts.2.2.1 k
  have noHand := SituatedNoReturn.comparison four onList g lowered i empty (one _)
    (SituatedNoReturn.ScoreOrder four onList g lowered pickIdle pickPos i)
  have tied : SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList lowered g four) =
      {.addSquare i} := by
    ext a
    cases a with
    | handOver => simpa using noHand
    | addJoining e => exact e.elim
    | addSquare k =>
      rcases two narrowPattern k with e|e
      · subst k
        have no : .addSquare (askOne narrowPattern) ∉
            SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList lowered g four) :=
          fun h => (not_le_of_gt loweredCost) ((cmp _).mp h i)
        have ne : askOne narrowPattern ≠ i := by unfold i askOne divideOne; simp
        exact iff_of_false no (fun h => ne (Move.addSquare.inj (Finset.mem_singleton.mp h)))
      · subst k
        have yes := (cmp i).mpr (fun j => by
          rcases two narrowPattern j with e|e
          · rw [e]; exact loweredCost.le
          · rw [e])
        exact iff_of_true yes (Finset.mem_singleton_self _)
  rw [reads view cat onList lesser four (by simp [extra])]
  rw [requested,extra]
  rw [show [Sum.inl narrowPattern.rowId].toFinset =
    ({Sum.inl narrowPattern.rowId} : Finset (SituatedSplitRow.Candidate Bool)) by simp]
  change (SituatedNextMove.tied onList four (SituatedFitRow.buildTrial onList lowered g four)).image _ = _
  rw [tied,Finset.image_singleton]
  rfl

end QuotedExample

end
end DarkTower.WarMachine.SituatedChancesChoice
