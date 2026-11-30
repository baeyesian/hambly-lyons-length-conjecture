import HamblyLyonsPoissonLength.Util
import HamblyLyonsPoissonLength.Proof.Root_SignatureSumTendsto
import Mathlib
import HamblyLyonsPoissonLength.Defs

open scoped BigOperators Topology
open Filter Set HamblyLyons

/-- The ordered Riemann–Stieltjes sums of a continuous bounded-variation path
converge to its signature coordinates, so the limit defining `signature` exists. -/
theorem HamblyLyonsPoissonLength.Root_SignatureSumTendsto {d : ℕ} (γ : BVPath d) (k : ℕ)
    (w : Fin k → Fin d) :
    Tendsto (fun n => signatureSum γ k n w) atTop (𝓝 (signature γ k w)) := by
  exact_reverting @HamblyLyonsPoissonLength.Root_SignatureSumTendsto.solution
