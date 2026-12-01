import DarkTower.WarMachine.TokenPreference
import DarkTower.WarMachine.Holes

/-!
# Per-step token preference schedule (`C_τ`)

The papers fix the FORM this module uses: a preference over outcomes at each
future step, and risk at each step taken against that step's preference.
Friston et al. 2017 index preferences by future time,
`U_τ = ln P(o_τ)` (`refs/friston2017.txt:288-290`), and equation 2.5 writes
`G(π) = Σ_τ G(π,τ)` with the cost summand `D[Q(o_τ|π) ‖ P(o_τ)]`
(`refs/friston2017.txt:483-500`): each summand's preference is the one at the
same `τ`.  Da Costa et al. 2020 equation 44 gives the outcome-form risk
`(A s^π_τ) · (log (A s^π_τ) − log C)` (`refs/dacosta2020.txt:1418-1423`), with
the time horizon `T` the natural terminal index (`refs/dacosta2020.txt:1303-1309`).

The papers do NOT fix the CONTENTS of `C_τ`.  The contents here — the weight
law (`lam`/`mu` per token, already in `TokenPreference`), the placement
semantics, and the waiting preference — are stipulated by the stack's registry
row `:preference-schedule` / `:C-tau`
(`futon2/holes/labs/wm-contract/aif-equations.edn:969-1007`), whose class is
`:stack-defined`, not derived from a paper:

* placement `everyStep` (the registry default): the weighted preference at
  every step;
* placement `terminal`: the weighted preference at `τ = horizon`, and before
  the horizon the uniform member over outcomes not ruled zero;
* ruled-zero outcomes carry exactly zero mass at every step.

The registry records as unresolved which placement the machine's runs used, so
placement is a parameter of the schedule, not a constant.

The waiting member divides mass evenly over `Finset.univ \ spec.zeroed`.  That
set is never empty: `PreferenceSpec.zeroed_proper` rules out `zeroed = univ`.
The emptiness question is therefore discharged by this stated hypothesis on the
spec, not by a silent default and not by an `Except` refusal.

The carrier is the one `Proof2/CostAtSchedule.machineOutcomeRiskAtSchedule`
consumes, `ℕ → Holes.PreferenceDistribution (fun _ : Vertex => Finset V)`.
The observation vertex is a parameter: the schedule fixes token-set masses,
and the consumer names the vertex they are read at.

This module is a mathematical model, not a correspondence claim about the
live machine.
-/

namespace DarkTower.WarMachine.TokenPreferenceSchedule

open scoped BigOperators
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.Holes

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

/-- Where the weighted preference is placed along the horizon.  A parameter,
per the registry's unresolved `:open` entry on which placement flights ran. -/
inductive Placement where
  /-- The weighted preference at every step (registry default). -/
  | everyStep
  /-- The weighted preference at `τ = horizon`; the uniform waiting member
  over non-ruled-zero outcomes at every other step. -/
  | terminal
  deriving DecidableEq, Repr

/-- A token preference schedule: the declared spec, the horizon, and the
placement of the weighted member. -/
structure PreferenceSchedule (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The declared token preference (the proved `TokenPreference` law). -/
  spec : PreferenceSpec V
  /-- Terminal step index `T`. -/
  horizon : ℕ
  /-- Where the weighted preference is placed. -/
  placement : Placement

/-- The waiting member: uniform over outcomes not ruled zero, exactly zero on
ruled-zero outcomes.  Well-defined because `spec.zeroed_proper` keeps
`Finset.univ \ spec.zeroed` nonempty. -/
def waitingMember (c : PreferenceSpec V) (o : Finset V) : ℝ :=
  if o ∈ c.zeroed then 0 else 1 / ((Finset.univ \ c.zeroed).card : ℝ)

theorem waiting_sdiff_nonempty (c : PreferenceSpec V) :
    (Finset.univ \ c.zeroed).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact c.zeroed_proper
    (Finset.eq_univ_of_forall (fun x => (Finset.sdiff_eq_empty_iff_subset.mp h)
      (Finset.mem_univ x)))

theorem waitingMember_nonneg (c : PreferenceSpec V) (o : Finset V) :
    0 ≤ waitingMember c o := by
  by_cases h : o ∈ c.zeroed
  · simp [waitingMember, h]
  · simp only [waitingMember, if_neg h]
    exact div_nonneg zero_le_one
      (Nat.cast_nonneg _)

theorem waitingMember_sum (c : PreferenceSpec V) :
    ∑ o ∈ (Finset.univ : Finset (Finset V)), waitingMember c o = 1 := by
  classical
  have hs : c.zeroed ⊆ (Finset.univ : Finset (Finset V)) := Finset.subset_univ _
  have hsplit : ∑ o ∈ (Finset.univ : Finset (Finset V)), waitingMember c o
      = ∑ o ∈ Finset.univ \ c.zeroed, waitingMember c o
        + ∑ o ∈ c.zeroed, waitingMember c o :=
    (Finset.sum_sdiff hs).symm
  have hz : ∑ o ∈ c.zeroed, waitingMember c o = 0 := by
    refine Finset.sum_eq_zero fun o ho => ?_
    simp [waitingMember, ho]
  have hcard : (0:ℝ) < ((Finset.univ \ c.zeroed).card : ℝ) := by
    exact_mod_cast (waiting_sdiff_nonempty c).card_pos
  have hd : ∑ o ∈ Finset.univ \ c.zeroed, waitingMember c o = 1 := by
    have hval : ∀ o ∈ Finset.univ \ c.zeroed,
        waitingMember c o = 1 / ((Finset.univ \ c.zeroed).card : ℝ) := by
      intro o ho
      simp [waitingMember, (Finset.mem_sdiff.mp ho).2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
      mul_one_div, div_self (ne_of_gt hcard)]
  rw [hsplit, hz, hd]
  norm_num

/-- The schedule member at step `τ`: the weighted preference under
`everyStep`, or at the horizon under `terminal`; the waiting member otherwise. -/
def tokenPreferenceMember (s : PreferenceSchedule V) (τ : ℕ) (o : Finset V) : ℝ :=
  match s.placement with
  | .everyStep => s.spec.preference o
  | .terminal => if τ = s.horizon then s.spec.preference o else waitingMember s.spec o

/-- The three cases of the member: weighted at every step, or weighted at the
horizon and waiting off it. -/
theorem tokenPreferenceMember_eq (s : PreferenceSchedule V) (τ : ℕ) (o : Finset V) :
    tokenPreferenceMember s τ o =
      if s.placement = .everyStep ∨ τ = s.horizon
        then s.spec.preference o
        else waitingMember s.spec o := by
  cases s with | mk spec horizon placement =>
  cases placement <;> simp [tokenPreferenceMember]

theorem tokenPreferenceMember_nonneg (s : PreferenceSchedule V) (τ : ℕ) (o : Finset V) :
    0 ≤ tokenPreferenceMember s τ o := by
  rw [tokenPreferenceMember_eq]
  by_cases h : s.placement = .everyStep ∨ τ = s.horizon
  · rw [if_pos h]; exact PreferenceSpec.preference_nonneg s.spec o
  · rw [if_neg h]; exact waitingMember_nonneg s.spec o

theorem tokenPreferenceMember_sum (s : PreferenceSchedule V) (τ : ℕ) :
    ∑ o ∈ (Finset.univ : Finset (Finset V)), tokenPreferenceMember s τ o = 1 := by
  simp_rw [tokenPreferenceMember_eq]
  by_cases h : s.placement = .everyStep ∨ τ = s.horizon
  · rw [Finset.sum_congr rfl (fun o _ => if_pos h)]
    exact PreferenceSpec.preference_sum s.spec
  · rw [Finset.sum_congr rfl (fun o _ => if_neg h)]
    exact waitingMember_sum s.spec

/-- Support of the carrier at vertex `v`: every token set, at `v`. -/
def supportAt (v : Vertex) : List (Holes.Outcome (fun _ : Vertex => Finset V)) :=
  Finset.univ.toList.map (fun o => ⟨v, o⟩)

/-- Mass of the carrier at vertex `v`: the schedule member at `v`, zero off `v`. -/
def massAt (s : PreferenceSchedule V) (v : Vertex) (τ : ℕ)
    (x : Holes.Outcome (fun _ : Vertex => Finset V)) : ℝ :=
  if x.1 = v then tokenPreferenceMember s τ x.2 else 0

theorem massAt_nonneg (s : PreferenceSchedule V) (v : Vertex) (τ : ℕ)
    (x : Holes.Outcome (fun _ : Vertex => Finset V)) :
    0 ≤ massAt s v τ x := by
  by_cases h : x.1 = v
  · rw [massAt, if_pos h]; exact tokenPreferenceMember_nonneg s τ x.2
  · rw [massAt, if_neg h]

theorem supportAt_map_massAt (s : PreferenceSchedule V) (v : Vertex) (τ : ℕ) :
    (supportAt v).map (massAt s v τ)
      = Finset.univ.toList.map (tokenPreferenceMember s τ) := by
  rw [supportAt, List.map_map]
  apply List.map_congr_left
  intro o _
  simp [massAt]

theorem supportAt_sum_massAt (s : PreferenceSchedule V) (v : Vertex) (τ : ℕ) :
    ((supportAt v).map (massAt s v τ)).sum = 1 := by
  rw [supportAt_map_massAt, Finset.sum_map_toList]
  exact tokenPreferenceMember_sum s τ

theorem supportAt_nodup (v : Vertex) : (supportAt (V := V) v).Nodup := by
  rw [supportAt]
  exact List.Nodup.map
    (f := fun o => (⟨v, o⟩ : Holes.Outcome (fun _ : Vertex => Finset V)))
    (fun (a b : Finset V)
        (h : (⟨v, a⟩ : Holes.Outcome (fun _ : Vertex => Finset V)) = ⟨v, b⟩) =>
      eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    (Finset.nodup_toList (Finset.univ : Finset (Finset V)))

theorem massAt_eq_zero_of_not_mem (s : PreferenceSchedule V) (v : Vertex) (τ : ℕ)
    (x : Holes.Outcome (fun _ : Vertex => Finset V))
    (hx : x ∉ supportAt v) : massAt s v τ x = 0 := by
  by_cases h : x.1 = v
  · exfalso
    apply hx
    cases h
    rw [supportAt, List.mem_map]
    exact ⟨x.2, Finset.mem_toList.mpr (Finset.mem_univ _), Sigma.eta x⟩
  · rw [massAt, if_neg h]

/-- The schedule member as the `Holes.PreferenceDistribution` carrier consumed
by `Proof2/CostAtSchedule.machineOutcomeRiskAtSchedule`: support is every
token set, placed at vertex `v`; mass off `v` is zero. -/
def tokenPreferenceDistribution (s : PreferenceSchedule V) (v : Vertex) (τ : ℕ) :
    PreferenceDistribution (fun _ : Vertex => Finset V) where
  support := fun _ => supportAt v
  mass := fun _ => massAt s v τ
  nonnegative := fun _ => massAt_nonneg s v τ
  normalised := fun _ => supportAt_sum_massAt s v τ
  support_nodup := fun _ => supportAt_nodup v
  mass_eq_zero_of_not_mem := fun _ => massAt_eq_zero_of_not_mem s v τ

/-- The per-step carrier: at step `τ`, the member distribution at vertex `v`. -/
def tokenPreferenceSchedule (s : PreferenceSchedule V) (v : Vertex) :
    ℕ → PreferenceDistribution (fun _ : Vertex => Finset V) :=
  fun τ => tokenPreferenceDistribution s v τ

/-- The carrier's mass at vertex `v` is the member. -/
theorem tokenPreferenceSchedule_mass (s : PreferenceSchedule V) (v : Vertex)
    (τ : ℕ) (o : Finset V) :
    (tokenPreferenceSchedule s v τ).mass () ⟨v, o⟩ = tokenPreferenceMember s τ o := by
  simp [tokenPreferenceSchedule, tokenPreferenceDistribution, massAt]

/-! ### Bad case: placement is observable

On the `Fin 3` fixture (`TokenPreference.Fixture.c0`, `zeroed = ∅`), take two
intermediate outcomes of different coverage, `{0}` and `{0,1}`.  Before the
horizon, terminal placement gives them equal (uniform) mass while the weighted
preference — and hence every-step placement — separates them.  Placement
changes the schedule. -/

namespace BadCase

open TokenPreference.Fixture

/-- The fixture spec at horizon `T`, terminal placement. -/
def fixtureTerminal (T : ℕ) : PreferenceSchedule (Fin 3) :=
  ⟨c0, T, .terminal⟩

/-- The fixture spec at horizon `T`, every-step placement. -/
def fixtureEveryStep (T : ℕ) : PreferenceSchedule (Fin 3) :=
  ⟨c0, T, .everyStep⟩

theorem terminal_waiting_uniform {T τ : ℕ} (hτ : τ ≠ T) :
    tokenPreferenceMember (fixtureTerminal T) τ {0}
      = tokenPreferenceMember (fixtureTerminal T) τ {0,1}
    ∧ tokenPreferenceMember (fixtureEveryStep T) τ {0}
      ≠ tokenPreferenceMember (fixtureEveryStep T) τ {0,1} := by
  constructor
  · simp [tokenPreferenceMember, fixtureTerminal, hτ, waitingMember, c0]
  · simp only [tokenPreferenceMember, fixtureEveryStep]
    exact ne_of_lt fixture_lt_2

/-- The placement changes the schedule: before the horizon the terminal and
every-step members differ as functions, because the waiting member equates
`{0}` and `{0,1}` while the weighted preference separates them. -/
theorem terminal_placement_matters {T τ : ℕ} (hτ : τ ≠ T) :
    tokenPreferenceMember (fixtureTerminal T) τ
      ≠ tokenPreferenceMember (fixtureEveryStep T) τ := by
  intro heq
  have h1 := congrFun heq {0}
  have h2 := congrFun heq {0,1}
  have hw1 : tokenPreferenceMember (fixtureTerminal T) τ {0}
      = waitingMember c0 {0} := by
    simp [tokenPreferenceMember, fixtureTerminal, hτ]
  have hw2 : tokenPreferenceMember (fixtureTerminal T) τ {0,1}
      = waitingMember c0 {0,1} := by
    simp [tokenPreferenceMember, fixtureTerminal, hτ]
  have hne1 : ({0} : Finset (Fin 3)) ∉ c0.zeroed := by simp [c0]
  have hne2 : ({0,1} : Finset (Fin 3)) ∉ c0.zeroed := by simp [c0]
  have hwait : waitingMember c0 {0} = waitingMember c0 {0,1} := by
    simp [waitingMember, hne1, hne2]
  have hpref : c0.preference {0} = c0.preference {0,1} := by
    have he1 : tokenPreferenceMember (fixtureEveryStep T) τ {0}
        = c0.preference {0} := rfl
    have he2 : tokenPreferenceMember (fixtureEveryStep T) τ {0,1}
        = c0.preference {0,1} := rfl
    rw [← he1, ← he2, ← h1, ← h2, hw1, hw2, hwait]
  exact absurd hpref (ne_of_lt fixture_lt_2)

end BadCase

end

end DarkTower.WarMachine.TokenPreferenceSchedule

#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.waitingMember_nonneg
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.waitingMember_sum
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.tokenPreferenceMember_eq
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.tokenPreferenceMember_nonneg
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.tokenPreferenceMember_sum
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.tokenPreferenceSchedule
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.tokenPreferenceSchedule_mass
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.BadCase.terminal_waiting_uniform
#print axioms DarkTower.WarMachine.TokenPreferenceSchedule.BadCase.terminal_placement_matters
