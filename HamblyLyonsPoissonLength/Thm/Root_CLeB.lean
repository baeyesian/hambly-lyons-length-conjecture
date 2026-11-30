import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_CLeB
import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- The factorial-normalized injective signature norm `c γ k` is at most the
operator signature norm `b γ k`. Used to transfer the growth of `c` to the
Poisson averages. -/
theorem HamblyLyonsPoissonLength.Root_CLeB {d : ℕ} (γ : BVPath d) (k : ℕ) : c γ k ≤ b γ k := by
  exact_reverting @HamblyLyonsPoissonLength.Root_CLeB.solution
