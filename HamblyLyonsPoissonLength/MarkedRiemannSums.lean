import HamblyLyonsPoissonLength.MarkedShuffle

open scoped BigOperators
open HamblyLyons HamblyLyons.Localization HamblyLyons.Localization.MarkedShuffle

noncomputable section
namespace HamblyLyons.Localization.MarkedRiemannSums

/-- The increment on a cell of the uniform partition with `n + 1` cells. -/
def increment {d : ℕ} (γ : BVPath d) (n : ℕ) (j : Fin (n + 1)) : Space d :=
  γ.path (((j : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) -
    γ.path ((j : ℕ) / (n + 1 : ℝ))

/-- Cell assignments preserve marker order and each prefix word's order,
with all letters of a prefix strictly before its marker. Other collisions
are allowed and will vanish as the mesh tends to zero. -/
def Respects {d m k N : ℕ} {P : PrefixMonomial d m}
    (x : Letters P k → Fin N) : Prop :=
  StrictMono (fun i : Fin m => x (Sum.inr (Sum.inl i))) ∧
    ∀ j : Fin P.length,
      StrictMono (fun i : Fin (P.get j).2.1 => x (Sum.inr (Sum.inr ⟨j, i⟩))) ∧
        ∀ i : Fin (P.get j).2.1,
          x (Sum.inr (Sum.inr ⟨j, i⟩)) < x (Sum.inr (Sum.inl (P.get j).1))

/-- The gap index counts marker cells strictly before the given letter's cell. -/
def cellGap {d m k N : ℕ} {P : PrefixMonomial d m}
    (x : Letters P k → Fin N) (a : Letters P k) : Fin (m + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun i : Fin m => x (Sum.inr (Sum.inl i)) < x a).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩

/-- Phase letters use the covector of their gap; marker and prefix letters
use the prescribed coordinate projections. -/
def letterCovector {d m k N : ℕ} {P : PrefixMonomial d m}
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (x : Letters P k → Fin N) (a : Letters P k) : Space d →L[ℝ] ℝ :=
  match a with
  | Sum.inl i => ℓ (cellGap x (Sum.inl i))
  | Sum.inr (Sum.inl i) => EuclideanSpace.proj (w i)
  | Sum.inr (Sum.inr ⟨j, i⟩) => EuclideanSpace.proj ((P.get j).2.2 i)

/-- The product of all labeled scalar increments for a cell assignment. -/
def term {d m k : ℕ} {P : PrefixMonomial d m} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (n : ℕ) (x : Letters P k → Fin (n + 1)) : ℝ :=
  ∏ a, letterCovector ℓ w x a (increment γ n (x a))

/-- The common-grid marked Stieltjes sum, before sorting all labeled cells. -/
def labeledSum {d m : ℕ} (γ : BVPath d)
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (P : PrefixMonomial d m) (k n : ℕ) : ℝ := by
  classical
  exact ∑ x : Letters P k → Fin (n + 1), if Respects x then term γ ℓ w n x else 0

end HamblyLyons.Localization.MarkedRiemannSums
