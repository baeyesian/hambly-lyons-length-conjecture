import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.KthRootB
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- If `c γ k` is positive for all large `k`, then `b γ k ^ (1 / k)` tends to
`length η` for every shortest path `η` with the same signature as `γ`. -/
theorem HamblyLyonsPoissonLength.KthRootB {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Filter.Tendsto (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop (nhds (length η)) := by
  exact_reverting @HamblyLyonsPoissonLength.KthRootB.solution
