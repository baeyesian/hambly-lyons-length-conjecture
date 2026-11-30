import HamblyLyonsPoissonLength.MarkedRiemannSums

open scoped BigOperators
open HamblyLyons HamblyLyons.Localization
open HamblyLyons.Localization.MarkedRiemannSums

noncomputable section
namespace HamblyLyons.Localization.PrefixQuadrature

/-- An ordered prefix-coordinate sum on the original uniform grid, stopping
at the left endpoint of cell `b`. The empty word has value one. -/
def prefixSum {d : ℕ} (γ : BVPath d) (n : ℕ) (b : Fin (n + 1)) (v : Word d) : ℝ :=
  ∑ x : Fin v.1 → Fin (n + 1),
    if StrictMono x ∧ ∀ i, x i < b then
      ∏ i, (increment γ n (x i)) (v.2 i) else 0

/-- The product of the prefix sums attached to the chosen marker cells. -/
def weightSum {d m : ℕ} (γ : BVPath d) (P : PrefixMonomial d m)
    (n : ℕ) (j : Fin m → Fin (n + 1)) : ℝ :=
  ∏ a : Fin P.length, prefixSum γ n (j (P.get a).1) (P.get a).2

/-- The right endpoint of a cell in the uniform partition into `n + 1` cells. -/
def gridTime (n : ℕ) (j : Fin (n + 1)) : Time :=
  ⟨((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ), by
    have hn : (0 : ℝ) < n + 1 := by positivity
    exact ⟨div_nonneg (by positivity) hn.le,
      (div_le_one hn).mpr (by exact_mod_cast j.isLt)⟩⟩

/-- Ordered coordinate-Stieltjes quadrature of a continuous test function,
with each prefix coordinate evaluated by its truncated common-grid sum.
The test function is sampled at the marker cells' right endpoints. -/
def markerSum {d m : ℕ} (γ : BVPath d) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (F : Times m → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin m → Fin (n + 1), if StrictMono j then
    weightSum γ P n j * F (fun i => gridTime n (j i)) *
      ∏ i, (increment γ n (j i)) (w i) else 0

end HamblyLyons.Localization.PrefixQuadrature
