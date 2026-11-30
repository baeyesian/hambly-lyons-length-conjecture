import HamblyLyonsPoissonLength.Thm.Root
import HamblyLyonsPoissonLength.Thm.LimsupB
import HamblyLyonsPoissonLength.Thm.KthRootC
import HamblyLyonsPoissonLength.Thm.KthRootB

/-!
# Hambly–Lyons length conjecture: the proposed Poisson limit

Source: Hambly–Lyons, Annals of Mathematics 171 (2010), Definition 3.12
and Conjecture 3.14, pp. 140–143.
https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n1-p02-p.pdf

The main theorem is `HamblyLyons.poisson_length`. The k-th-root forms are
`HamblyLyons.limsup_root_length`, `HamblyLyons.root_length_injective` and
`HamblyLyons.root_length`. Paths are continuous BV
paths on [0,1], with no absolute-continuity or nonzero-length assumption.
The reduced representative is specified by the shortest-length property,
which Hambly–Lyons identify with the tree-reduced path (Corollary 1.6, p. 115; the paragraph
before Conjecture 3.14, p. 143). Uniqueness up to translation and
reparametrization is unnecessary for this numerical conclusion.
-/

open scoped BigOperators Topology
open Filter Set

namespace HamblyLyons

/-- Every continuous BV path, and every shortest representative of its
signature, satisfies the proposed Poisson limit. -/
theorem poisson_length {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Tendsto (fun α : ℝ => 1 + Real.log (poissonAverage γ α) / α)
      atTop (𝓝 (length η)) := by
  exact HamblyLyonsPoissonLength.Root γ η hη

/-- For every shortest representative `η` of the signature of `γ`, the limsup
of `b γ k ^ (1 / k)` is the length of `η`. -/
theorem limsup_root_length {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Filter.limsup (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop = length η := by
  exact HamblyLyonsPoissonLength.LimsupB γ η hη

/-- If `c γ k` is positive for all large `k`, then `c γ k ^ (1 / k)` tends to
the length of every shortest representative `η` of the signature of `γ`. -/
theorem root_length_injective {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Tendsto (fun k : ℕ => Real.rpow (c γ k) (1 / (k : ℝ))) atTop (𝓝 (length η)) := by
  exact HamblyLyonsPoissonLength.KthRootC γ η hη hpos

/-- If `c γ k` is positive for all large `k`, then `b γ k ^ (1 / k)` tends to
the length of every shortest representative `η` of the signature of `γ`. -/
theorem root_length {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Tendsto (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop (𝓝 (length η)) := by
  exact HamblyLyonsPoissonLength.KthRootB γ η hη hpos

end HamblyLyons

#print axioms HamblyLyons.poisson_length
#print axioms HamblyLyons.limsup_root_length
#print axioms HamblyLyons.root_length_injective
#print axioms HamblyLyons.root_length
