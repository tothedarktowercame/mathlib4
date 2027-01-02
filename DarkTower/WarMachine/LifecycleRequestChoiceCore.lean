import DarkTower.WarMachine.LifecycleRequestTable

/-! The request table and its receipt update, below the click. -/
namespace DarkTower.WarMachine.LifecycleRequestChoice
open LifecycleRequestTable (Outcome Rates Receipt)
open scoped Classical
noncomputable section

structure Counts where
  conc : Outcome → ℚ
  nonneg : ∀ i, 0 ≤ conc i
  positiveTotal : 0 < ∑ i, conc i

def total (c : Counts) : ℚ := ∑ i, c.conc i

def law (c : Counts) (i : Outcome) : ℚ := c.conc i / total c

def ofPositive (c : LifecycleRequestTable.Counts) : Counts :=
  ⟨c.conc, fun i => (c.pos i).le, LifecycleRequestTable.totalPos c⟩

/-- Provisional start, ruled by claude-67 on 2027-01-02. Use the existing
strength and put all its weight on full. -/
def startCounts : Counts where
  conc i := if i = .full then LifecycleRequestTable.settings.2.1 else 0
  nonneg i := by split <;> norm_num [LifecycleRequestTable.settings]
  positiveTotal := by
    rw [LifecycleRequestTable.sumThree]
    norm_num [LifecycleRequestTable.settings]; simp

theorem startCover : law startCounts .full = 1 := by
  unfold law total
  rw [LifecycleRequestTable.sumThree]
  norm_num [startCounts,LifecycleRequestTable.settings]; simp

theorem normalized (c : Counts) : ∑ i, law c i = 1 := by
  simp only [law, ← Finset.sum_div]
  exact div_self c.positiveTotal.ne'

theorem lawBounds (c : Counts) (i : Outcome) : 0 ≤ law c i ∧ law c i ≤ 1 := by
  refine ⟨div_nonneg (c.nonneg i) c.positiveTotal.le, (div_le_one c.positiveTotal).2 ?_⟩
  exact Finset.single_le_sum (fun j _ => c.nonneg j) (Finset.mem_univ i)

/-- The same retention and increment as LifecycleRequestTable.add. -/
def add (r : Rates) (c : Counts) (answer : Outcome) : Counts where
  conc i := r.ω * c.conc i + if i = answer then r.η else 0
  nonneg i := add_nonneg (mul_nonneg r.keep.le (c.nonneg i)) (by
    split
    · exact r.learn
    · rfl)
  positiveTotal := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact add_pos_of_pos_of_nonneg (mul_pos r.keep c.positiveTotal) r.learn

theorem agreesWithAdd (r : Rates) (c : LifecycleRequestTable.Counts) (answer : Outcome) :
    add r (ofPositive c) answer = ofPositive (LifecycleRequestTable.add r c answer) := rfl

theorem totalAfter (r : Rates) (c : Counts) (answer : Outcome) :
    total (add r c answer) = r.ω * total c + r.η := by
  simp [total,add,Finset.sum_add_distrib,← Finset.mul_sum]

theorem fullKeepsCover (r : Rates) (c : Counts) : law c .full ≤ law (add r c .full) .full := by
  have bound : c.conc .full ≤ total c :=
    Finset.single_le_sum (fun j _ => c.nonneg j) (Finset.mem_univ Outcome.full)
  unfold law
  have before : 0 < total c := c.positiveTotal
  have after : 0 < total (add r c .full) := (add r c .full).positiveTotal
  rw [div_le_div_iff₀ before after,totalAfter]
  simp only [add,if_true]
  nlinarith [mul_nonneg r.learn (sub_nonneg.mpr bound)]

structure Table where
  counts : Counts
  seen : Finset (String × ℕ)

def initial : Table := ⟨startCounts,∅⟩

/-- The caller supplies the same fromMove receipt as LifecycleRequestTable.
An unanswered request spends its receipt but does not update the counts. -/
def update (r : Rates) (t : Table) (a : Receipt) : Table :=
  if a.id ∈ t.seen then t else
    ⟨a.answer.elim t.counts (add r t.counts), insert a.id t.seen⟩

theorem silentCounts (r : Rates) (t : Table) (a : Receipt) (h : a.answer = none) :
    (update r t a).counts = t.counts := by
  simp [update,h]; split <;> rfl

theorem once (r : Rates) (t : Table) (a : Receipt) :
    update r (update r t a) a = update r t a := by
  have seen : a.id ∈ (update r t a).seen := by
    unfold update
    split
    · assumption
    · simp
  exact if_pos seen

def carry (r : Rates) (t : Table) (xs : List Receipt) := xs.foldl (update r) t

theorem betweenClicks (r : Rates) (t : Table) (xs ys : List Receipt) :
    carry r t (xs ++ ys) = carry r (carry r t xs) ys := List.foldl_append

end
end DarkTower.WarMachine.LifecycleRequestChoice
