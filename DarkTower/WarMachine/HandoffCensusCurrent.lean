import DarkTower.WarMachine.HandoffCensus

/-!
# Generated current WM handoff census

This adapter is bound to the exact Clojure source-declaration bytes and the
exact EDN registry bytes checked by `futon2.aif.handoff-site-index/certificate`.
It certifies the scanner's discovered population, not every syntactically
possible future way to hand data between components. Regenerate on either
digest changing.
-/

namespace DarkTower.WarMachine.HandoffCensusCurrent

open DarkTower.WarMachine.HandoffCensus

def current : Census where
  discovered := {":selection/task-trial-to-runner"}
  registered := {
    ":execution/author", ":execution/build-cure",
    ":execution/open-cascade-author", ":execution/open-cascade-delivery-check",
    ":execution/open-cascade-reviewer", ":hygiene/test-registry-currency",
    ":interpretation/legacy-action", ":interpretation/want",
    ":preflight/quota-probe", ":reading/concern",
    ":reading/occurrence-squares", ":reading/operator-focus",
    ":reading/selected-target", ":reading/want-recruitment",
    ":record/decision-to-requirements", ":repair/loop-owner-notification",
    ":report/requirements-check", ":review/initial", ":review/revision",
    ":review/standing-decision", ":runner/agency-transport",
    ":selection/task-trial-to-runner", ":self-heal/producer-invoke"}
  verified := {
    ":execution/author", ":execution/build-cure",
    ":execution/open-cascade-author", ":execution/open-cascade-delivery-check",
    ":execution/open-cascade-reviewer", ":hygiene/test-registry-currency",
    ":interpretation/legacy-action", ":interpretation/want",
    ":preflight/quota-probe", ":reading/concern",
    ":reading/occurrence-squares", ":reading/operator-focus",
    ":reading/selected-target", ":reading/want-recruitment",
    ":record/decision-to-requirements", ":repair/loop-owner-notification",
    ":report/requirements-check", ":review/initial", ":review/revision",
    ":review/standing-decision", ":runner/agency-transport",
    ":selection/task-trial-to-runner", ":self-heal/producer-invoke"}
  sourceDigest := "4d015a6812fb30a9b536560709235892dd099122e2b24f13720348c9014c752e"
  registryDigest := "2a412d283a27daefb85234b12734ba243f216200f42f616450f5276561e05fe5"
  sourceBound := by decide
  registryBound := by decide

example : (unregistered current).card = 0 := by native_decide
example : (unverified current).card = 0 := by native_decide
example : current.discovered ⊆ current.verified := by
  exact all_discovered_verified current (by native_decide) (by native_decide)

end DarkTower.WarMachine.HandoffCensusCurrent
