import DarkTower.WarMachine.ScanLearning

/-!
# Scan likelihoods with key-dependent outcome types

Parr et al. describe distinct outcome modalities as having “a separate A
tensor for each modality” (`refs/parr2022.txt:6532-6543`).  This module gives
each scan key its own finite outcome type, and hence its own likelihood
parameter array and count vector.

The literature supplies the separate likelihood models, but does not derive
their conditional independence.  Summing the used keys' log predictives is
the registry's stack-defined combination rule
(`futon2/holes/labs/wm-contract/aif-equations.edn:1133-1142`).
-/

namespace DarkTower.WarMachine.ScanKeysHeterogeneous

open scoped BigOperators
open DarkTower.WarMachine.DirichletLearning
open DarkTower.WarMachine.ScanLearning

noncomputable section

variable {K S : Type*} {O : K → Type*}

/-- The status log likelihood for a family whose outcome carrier depends on
the scan key.  Every used key contributes its own integrated predictive. -/
def scanStatusLogLikelihoodHet [Fintype K] [(k : K) → Fintype (O k)]
    [(k : K) → Nonempty (O k)] (used : Finset K)
    (alpha : (k : K) → DirichletParams (O k) S)
    (counts : (k : K) → O k → ℕ) (status : S) : ℝ :=
  ∑ key ∈ used, dirichletMultinomialLogPredictive
    (fun o => (alpha key).conc o status) (fun o => (alpha key).pos o status) (counts key)

/-- A constant dependent outcome family is definitionally the existing
common-carrier scan likelihood. -/
theorem scanStatusLogLikelihoodHet_const {O₀ : Type*} [Fintype K]
    [Fintype O₀] [Nonempty O₀] (used : Finset K)
    (alpha : K → DirichletParams O₀ S) (counts : K → O₀ → ℕ) (status : S) :
    scanStatusLogLikelihoodHet (O := fun _ => O₀) used alpha counts status =
      scanStatusLogLikelihood used alpha counts status := rfl

/-- With no used keys, the heterogeneous scan log likelihood is zero. -/
theorem scanStatusLogLikelihoodHet_empty [Fintype K] [(k : K) → Fintype (O k)]
    [(k : K) → Nonempty (O k)] (alpha : (k : K) → DirichletParams (O k) S)
    (counts : (k : K) → O k → ℕ) (status : S) :
    scanStatusLogLikelihoodHet (O := O) ∅ alpha counts status = 0 := by
  simp [scanStatusLogLikelihoodHet]

/-- Adding a previously unused key adds exactly that key's log predictive. -/
theorem scanStatusLogLikelihoodHet_insert [Fintype K] [DecidableEq K]
    [(k : K) → Fintype (O k)] [(k : K) → Nonempty (O k)]
    (used : Finset K) (key : K) (hkey : key ∉ used)
    (alpha : (k : K) → DirichletParams (O k) S)
    (counts : (k : K) → O k → ℕ) (status : S) :
    scanStatusLogLikelihoodHet (O := O) (insert key used) alpha counts status =
      dirichletMultinomialLogPredictive
        (fun o => (alpha key).conc o status) (fun o => (alpha key).pos o status) (counts key) +
      scanStatusLogLikelihoodHet (O := O) used alpha counts status := by
  simp [scanStatusLogLikelihoodHet, hkey]

/-- A two-key outcome family with genuinely different carriers. -/
def boolFin3Outcome : Bool → Type
  | false => Bool
  | true => Fin 3

instance boolFin3OutcomeFintype (key : Bool) : Fintype (boolFin3Outcome key) := by
  cases key <;> simp [boolFin3Outcome] <;> infer_instance

instance boolFin3OutcomeNonempty (key : Bool) : Nonempty (boolFin3Outcome key) := by
  cases key <;> simp [boolFin3Outcome] <;> infer_instance

/-- **Heterogeneous two-key witness.**  For a Boolean-outcome key and a
three-outcome key, using both keys gives exactly the sum of their two
integrated log-predictive terms.  This is the structural equation; no
closed-form numeric concentrations are imposed. -/
theorem boolFin3_twoKey_sum
    (alpha : (key : Bool) → DirichletParams (boolFin3Outcome key) S)
    (counts : (key : Bool) → boolFin3Outcome key → ℕ) (status : S) :
    scanStatusLogLikelihoodHet (O := boolFin3Outcome) Finset.univ alpha counts status =
      dirichletMultinomialLogPredictive
        (fun o => (alpha false).conc o status) (fun o => (alpha false).pos o status)
        (counts false) +
      dirichletMultinomialLogPredictive
        (fun o => (alpha true).conc o status) (fun o => (alpha true).pos o status)
        (counts true) := by
  simp [scanStatusLogLikelihoodHet]
  ring

end

#print axioms scanStatusLogLikelihoodHet
#print axioms scanStatusLogLikelihoodHet_const
#print axioms scanStatusLogLikelihoodHet_empty
#print axioms scanStatusLogLikelihoodHet_insert
#print axioms boolFin3Outcome
#print axioms boolFin3OutcomeFintype
#print axioms boolFin3OutcomeNonempty
#print axioms boolFin3_twoKey_sum

end DarkTower.WarMachine.ScanKeysHeterogeneous
