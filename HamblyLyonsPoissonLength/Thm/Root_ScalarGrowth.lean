import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ScalarGrowth
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- For every shortest path `η` with the same signature as `γ`, the limsup of
`c γ k ^ (1 / k)` is `length η`. Used for the lower bound on the Poisson
averages. -/
theorem HamblyLyonsPoissonLength.Root_ScalarGrowth {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Filter.limsup (fun k : ℕ => Real.rpow (c γ k) (1 / (k : ℝ))) atTop =
      length η := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ScalarGrowth.solution
