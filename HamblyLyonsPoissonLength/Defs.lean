import Mathlib

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace HamblyLyons

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Operator (d : ℕ) := Space (d + 1) →L[ℝ] Space (d + 1)

-- DEF:
/-- A continuous finite-length path on [0,1]. Mathlib's `BoundedVariationOn`
uses the supremum of Euclidean polygonal lengths. Values outside [0,1]
are ignored; every path on that closed interval admits such an extension. -/
structure BVPath (d : ℕ) where
  path : ℝ → Space d
  continuous : ContinuousOn path (Icc 0 1)
  bv : BoundedVariationOn path (Icc 0 1)

-- DEF:
/-- The standard 1-variation length, finite by `BVPath.bv`. -/
def length {d : ℕ} (γ : BVPath d) : ℝ :=
  (eVariationOn γ.path (Icc 0 1)).toReal

-- DEF:
/-- Coordinates in the standard tensor basis
`e_(w 0) ⊗ ... ⊗ e_(w (k-1))` of `(ℝ^d)^{⊗k}`.
This is a coordinate presentation of the entire tensor, not a diagonal
or symmetric tensor quotient; all `d^k` coordinates are retained. -/
abbrev Tensor (d k : ℕ) := (Fin k → Fin d) → ℝ

-- DEF:
/-- Ordered Riemann–Stieltjes sum for one signature coordinate (an
approximation of the iterated integral of Hambly–Lyons, Definition 1.1).
`j` chooses k distinct partition cells in increasing time order. The
uniform partition has n+1 cells, and the product contains their coordinate
increments. For continuous BV paths, the omitted same-cell terms vanish
as the mesh tends to zero; no derivative of the path is used. -/
def signatureSum {d : ℕ} (γ : BVPath d) (k n : ℕ) : Tensor d k :=
  fun w => ∑ j : Fin k → Fin (n + 1),
    if StrictMono j then
      ∏ i : Fin k,
        (γ.path (((j i : ℕ) + 1 : ℝ) / (n + 1 : ℝ)) (w i) -
          γ.path ((j i : ℕ) / (n + 1 : ℝ)) (w i))
    else 0

-- DEF:
/-- The full degree-k iterated Riemann–Stieltjes integral, in coordinates,
as the limit of ordered sums. Existence of these limits for continuous BV
paths is the theorem
`HamblyLyonsPoissonLength.Root_SignatureSumTendsto`. -/
def signature {d : ℕ} (γ : BVPath d) (k : ℕ) : Tensor d k :=
  fun w => limUnder atTop (fun n => signatureSum γ k n w)

-- DEF:
/-- The tensor map in Definition 3.12. The list product is in increasing
index order, so operator multiplication is the prescribed noncommutative
product `F₁(v₁) ... Fₖ(vₖ)`. -/
def operatorEvaluation {d k : ℕ} (x : Tensor d k)
    (F : Fin k → Space d →L[ℝ] Operator d) : Operator d :=
  ∑ w : Fin k → Fin d,
    x w • (List.ofFn (fun i => F i (EuclideanSpace.single (w i) 1))).prod

-- DEF:
/-- Precisely the algebra tensor norm of Hambly–Lyons Definition 3.12,
with A = End(ℝ^(d+1)). Both continuous-linear-map norms are the operator
norms induced by Euclidean norms. The constraint is equality to one. -/
def algebraTensorNorm {d k : ℕ} (x : Tensor d k) : ℝ :=
  sSup {z : ℝ | ∃ F : Fin k → Space d →L[ℝ] Operator d,
    (∀ i, ‖F i‖ = 1) ∧ z = ‖operatorEvaluation x F‖}

-- DEF:
/-- Equality of all signature tensors, including the empty tensor. -/
def SameSignature {d : ℕ} (γ η : BVPath d) : Prop :=
  ∀ k, signature γ k = signature η k

-- DEF:
/-- The shortest representative of a signature class, the characterization
of the tree-reduced representative used in Conjecture 3.14. The comparison
is with every continuous BV path in the same ambient Euclidean space,
not just smooth paths or paths with a chosen speed. -/
def IsReducedRepresentative {d : ℕ} (γ η : BVPath d) : Prop :=
  SameSignature γ η ∧
    ∀ ζ : BVPath d, SameSignature γ ζ → length η ≤ length ζ

-- DEF:
/-- The sequence b_k of Hambly–Lyons, p. 142. The empty signature has norm one. -/
def b {d : ℕ} (γ : BVPath d) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Nat.factorial (k + 1) : ℝ) *
      algebraTensorNorm (signature γ (k + 1))

-- DEF:
/-- The unnormalized exponential generating function B(α). -/
def exponentialAverage (u : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑' k : ℕ, α ^ k / (Nat.factorial k : ℝ) * u k

-- DEF:
/-- The Poisson average C_α of Hambly–Lyons, Theorem 10 (p. 143). -/
def poissonAverage {d : ℕ} (γ : BVPath d) (α : ℝ) : ℝ :=
  Real.exp (-α) * exponentialAverage (b γ) α

end HamblyLyons
