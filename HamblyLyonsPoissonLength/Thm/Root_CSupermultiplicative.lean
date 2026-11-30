import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_CSupermultiplicative
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- The injective signature sequence is supermultiplicative:
`c γ p * c γ q ≤ c γ (p + q)`. Used for the lower bound on the Poisson
averages. -/
theorem HamblyLyonsPoissonLength.Root_CSupermultiplicative {d : ℕ} (γ : BVPath d) (p q : ℕ) :
    c γ p * c γ q ≤ c γ (p + q) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_CSupermultiplicative.solution
