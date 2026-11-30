import Mathlib
import HamblyLyonsPoissonLength.Defs
import HamblyLyonsPoissonLength.Scalar
import HamblyLyonsPoissonLength.Thm.Root_SignatureSumTendsto

noncomputable section
open scoped BigOperators Topology
open Set MeasureTheory Filter

namespace HamblyLyons.Localization

abbrev Time := Icc (0 : ℝ) 1
abbrev Times (m : ℕ) := Fin m → Time
abbrev Word (d : ℕ) := Σ k : ℕ, Fin k → Fin d
abbrev PrefixMonomial (d m : ℕ) := List (Fin m × Word d)

/-- The signature coordinate of the path stopped at time `t`, defined by scaled sums. -/
def prefixCoordinate {d : ℕ} (γ : BVPath d) (t : Time) (w : Word d) : ℝ :=
  limUnder atTop fun n : ℕ => ∑ j : Fin w.1 → Fin (n + 1),
    if StrictMono j then
      ∏ i : Fin w.1,
        (γ.path ((t : ℝ) * (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ))) (w.2 i) -
          γ.path ((t : ℝ) * ((j i : ℕ) / (n + 1 : ℝ))) (w.2 i))
    else 0

/-- One monomial in prefix-signature coordinates evaluated at the marker times. -/
def weight {d m : ℕ} (γ : BVPath d) (P : PrefixMonomial d m) (t : Times m) : ℝ :=
  (P.map fun iw => prefixCoordinate γ (t iw.1) iw.2).prod

/-- Positive or negative coordinate Stieltjes measure, restricted to the path interval. -/
def coordinateMeasure {d : ℕ} (γ : BVPath d) (a : Fin d) (b : Bool) : Measure Time :=
  let h := HamblyLyonsPoissonLength.Root_SignatureSumTendsto.coordinate_measures γ a
  Measure.map (projIcc 0 1 (by norm_num))
    ((if b then h.choose else h.choose_spec.choose).restrict (Ioc 0 1))

/-- Product coordinate measures on the ordered marker simplex. -/
def simplexMeasure {d m : ℕ} (γ : BVPath d) (w : Fin m → Fin d)
    (ε : Fin m → Bool) : Measure (Times m) :=
  (Measure.pi fun i => coordinateMeasure γ (w i) (ε i)).restrict {t | StrictMono t}

/-- Marker times with the two path endpoints adjoined. -/
def partition {m : ℕ} (t : Times m) : Fin (m + 2) → Time :=
  Fin.cons ⟨0, by norm_num⟩ (Fin.snoc t ⟨1, by norm_num⟩)

/-- Sum of independently projected increments between successive markers. -/
def phase {d m : ℕ} (γ : BVPath d) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (t : Times m) : ℝ :=
  ∑ i : Fin (m + 1), ℓ i
    (γ.path (partition t i.succ) - γ.path (partition t i.castSucc))

/-- Sign of a term in the expansion of the product of signed coordinate measures. -/
def signedWeight {d m : ℕ} (γ : BVPath d) (P : PrefixMonomial d m)
    (ε : Fin m → Bool) (t : Times m) : ℝ :=
  (∏ i, if ε i then (1 : ℝ) else -1) * weight γ P t

/-- A positive measure forming one half of the weighted signed pushforward. -/
def partMeasure {d m : ℕ} (γ : BVPath d) (ℓ : Fin (m + 1) → Space d →L[ℝ] ℝ)
    (w : Fin m → Fin d) (P : PrefixMonomial d m) (b : Bool) : Measure ℝ :=
  ∑ ε : Fin m → Bool, Measure.map (phase γ ℓ)
    ((simplexMeasure γ w ε).withDensity fun t =>
      ENNReal.ofReal (if b then signedWeight γ P ε t else -signedWeight γ P ε t))

end HamblyLyons.Localization
