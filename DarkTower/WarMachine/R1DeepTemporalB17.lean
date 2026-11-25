import DarkTower.WarMachine.R1DeepTemporal

/-!
# B17 in the deep temporal form

The B17 records (futon3c `holes/missions/M-cascade-live-causal.md`, cookie-jar case), read
through `R1DeepTemporal`. The trace channel's likelihoods are placeholders for Joe to
calibrate (same numbers as `R1RecordsB17`): a trace of use is seen with probability 1/10,
1/10, 3/10, 4/10, 7/10 at rungs none … realised.

* `noTrace_realised`: from a uniform slow belief, the click's record "no trace of use"
  (o6) moves REALISED from 1/5 to 3/34. In the count form (`R1RecordsB17`) the same record
  moved it to 37/204, because counts smoothed it as one more trial among five; here it is
  Bayes on the state, as the literature has it, and the size of the move is set by the
  likelihood alone, which is why calibrating A matters.
-/

namespace DarkTower.WarMachine.R1DeepTemporalB17

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief
open DarkTower.WarMachine.R1DeepTemporal

noncomputable section

def uniform : SlowBelief where
  p := fun _ => 1 / 5
  nonneg := fun _ => by norm_num
  sum_one := by rw [sum_rung]; norm_num

def traceProb : Rung → ℝ
  | .none => 1 / 10
  | .available => 1 / 10
  | .used => 3 / 10
  | .witnessed => 4 / 10
  | .realised => 7 / 10

def traceChannel : ProbabilityKernel Rung Bool :=
  finiteKernel (fun k seen => if seen then traceProb k else 1 - traceProb k)
    (by intro k seen; cases k <;> cases seen <;> simp [traceProb] <;> norm_num)
    (by intro k; simp)

theorem channel_false (k : Rung) : traceChannel.mass k false = 1 - traceProb k := by
  simp [traceChannel, finiteKernel]

theorem evid_noTrace : evid uniform.p traceChannel [false] = 17 / 25 := by
  unfold evid lik
  rw [sum_rung]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    channel_false, traceProb, uniform]
  norm_num

theorem noTrace_realised :
    (update uniform traceChannel [false] (by rw [evid_noTrace]; norm_num)).p .realised =
      3 / 34 := by
  show uniform.p .realised * lik traceChannel [false] .realised /
    evid uniform.p traceChannel [false] = 3 / 34
  rw [evid_noTrace]
  simp only [lik, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    channel_false, traceProb, uniform]
  norm_num

end
end DarkTower.WarMachine.R1DeepTemporalB17
