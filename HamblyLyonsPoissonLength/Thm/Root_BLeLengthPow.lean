import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_BLeLengthPow
import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- The factorial-normalized operator signature norm `b γ k` is at most the
`k`th power of the length of `γ`. Used for summability and for the upper
bound on the Poisson averages. -/
theorem HamblyLyonsPoissonLength.Root_BLeLengthPow {d : ℕ} (γ : BVPath d) (k : ℕ) :
    b γ k ≤ length γ ^ k := by
  exact_reverting @HamblyLyonsPoissonLength.Root_BLeLengthPow.solution
