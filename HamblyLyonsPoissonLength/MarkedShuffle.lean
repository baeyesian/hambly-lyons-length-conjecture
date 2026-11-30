import Mathlib
import HamblyLyonsPoissonLength.Localization

open scoped BigOperators Topology
open Set MeasureTheory HamblyLyons HamblyLyons.Localization

noncomputable section
namespace HamblyLyons.Localization.MarkedShuffle

/-- Distinct labels for the phase factors, markers, and each prefix-word factor. -/
abbrev Letters {d m : ℕ} (P : PrefixMonomial d m) (k : ℕ) :=
  Fin k ⊕ (Fin m ⊕ Σ j : Fin P.length, Fin (P.get j).2.1)

/-- A placement assigns every labeled integration variable its global time rank. -/
abbrev Placement {d m : ℕ} (P : PrefixMonomial d m) (k : ℕ) :=
  Letters P k ≃ Fin (Fintype.card (Letters P k))

/-- The marker order and the internal order and upper endpoint of every prefix word. -/
def Admissible {d m k : ℕ} {P : PrefixMonomial d m} (e : Placement P k) : Prop :=
  StrictMono (fun i : Fin m => e (Sum.inr (Sum.inl i))) ∧
    ∀ j : Fin P.length,
      StrictMono (fun i : Fin (P.get j).2.1 => e (Sum.inr (Sum.inr ⟨j, i⟩))) ∧
        ∀ i : Fin (P.get j).2.1,
          e (Sum.inr (Sum.inr ⟨j, i⟩)) < e (Sum.inr (Sum.inl (P.get j).1))

/-- The gap of a letter is the number of markers earlier than that letter. -/
def gap {d m k : ℕ} {P : PrefixMonomial d m} (e : Placement P k)
    (a : Letters P k) : Fin (m + 1) := by
  classical
  exact ⟨(Finset.univ.filter fun i : Fin m => e (Sum.inr (Sum.inl i)) < e a).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m))⟩

/-- Read the covector word in global time order, using the appropriate gap covector
for each phase letter and coordinate projections for all fixed letters. -/
def covectors {d m k : ℕ} {P : PrefixMonomial d m}
    (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ) (w : Fin m → Fin d)
    (e : Placement P k) (r : Fin (Fintype.card (Letters P k))) : Space d →L[ℝ] ℝ :=
  match e.symm r with
  | Sum.inl i => ℓ (gap e (Sum.inl i))
  | Sum.inr (Sum.inl i) => EuclideanSpace.proj (w i)
  | Sum.inr (Sum.inr ⟨j, i⟩) => EuclideanSpace.proj ((P.get j).2.2 i)

end HamblyLyons.Localization.MarkedShuffle
