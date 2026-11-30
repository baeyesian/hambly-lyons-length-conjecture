import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_ExponentialAverageLowerBound
import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- For sequences with `u 0 = v 0 = 1` and `0 ≤ v k ≤ u k ≤ L ^ k`, if `v` is
supermultiplicative and the limsup of `v k ^ (1 / k)` is `L > 0`, then for
every `r < L`, `log (exponentialAverage u α) / α > r` for all large `α`.
Used for the lower half of the main limit. -/
theorem HamblyLyonsPoissonLength.Root_ExponentialAverageLowerBound {u v : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (hv : ∀ k, 0 ≤ v k) (hvu : ∀ k, v k ≤ u k)
    (huL : ∀ k, u k ≤ L ^ k)
    (hmul : ∀ p q, v p * v q ≤ v (p + q))
    (hgrowth : Filter.limsup
      (fun k : ℕ => Real.rpow (v k) (1 / (k : ℝ))) atTop = L) :
    ∀ r < L, ∀ᶠ α : ℝ in atTop,
      r < Real.log (exponentialAverage u α) / α := by
  exact_reverting @HamblyLyonsPoissonLength.Root_ExponentialAverageLowerBound.solution
