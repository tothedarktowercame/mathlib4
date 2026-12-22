import DarkTower.AIF.PolicyVariationalFreeEnergy

/-! Compatibility exports for the variational free-energy declarations. -/

namespace DarkTower.WarMachine.PolicyVariationalFreeEnergy

export DarkTower.AIF.PolicyVariationalFreeEnergy (evidence qsupport variationalFreeEnergy
  posterior qsupport_pos sum_qsupport_eq sum_qsupport_le sum_qsupport posterior_nonneg
  posterior_sum psi_nonneg psi_eq_zero_iff klTerm_nonneg klTerm_eq_zero_iff klSum vfeReal_eq
  klSum_nonneg klSum_eq_zero_iff vfe_ge_neg_log_evidence vfe_posterior_eq
  vfe_eq_neg_log_evidence_iff vfe_eq_top_of_impossible likF priorF likF_nonneg priorF_nonneg
  priorF_sum evidenceF evidenceF_pos fixtureF_posterior fixtureF_impossible)

end DarkTower.WarMachine.PolicyVariationalFreeEnergy
