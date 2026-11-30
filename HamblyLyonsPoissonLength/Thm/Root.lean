import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root
import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- For every continuous bounded-variation path `γ` and every shortest path `η`
with the same signature, `1 + log (poissonAverage γ α) / α` tends to
`length η` as `α → ∞`. -/
theorem HamblyLyonsPoissonLength.Root {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Tendsto (fun α : ℝ => 1 + Real.log (poissonAverage γ α) / α)
      atTop (𝓝 (length η)) := by
  exact_reverting @HamblyLyonsPoissonLength.Root.solution
