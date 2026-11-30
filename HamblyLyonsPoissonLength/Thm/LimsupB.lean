import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.LimsupB
import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- For every shortest path `η` with the same signature as `γ`, the limsup of
`b γ k ^ (1 / k)` is `length η`. -/
theorem HamblyLyonsPoissonLength.LimsupB {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Filter.limsup (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop = length η := by
  exact_reverting @HamblyLyonsPoissonLength.LimsupB.solution
