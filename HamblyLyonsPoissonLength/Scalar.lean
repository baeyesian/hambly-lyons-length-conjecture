import HamblyLyonsPoissonLength.Defs

noncomputable section

open scoped BigOperators Topology
open Filter Set

namespace HamblyLyons

-- DEF:
/-- Evaluation of a tensor against independently chosen Euclidean
covectors, i.e. the scalar word coefficient. -/
def scalarEvaluation {d k : ℕ} (x : Tensor d k)
    (ℓ : Fin k → Space d →L[ℝ] ℝ) : ℝ :=
  ∑ w : Fin k → Fin d,
    x w * ∏ i : Fin k, ℓ i (EuclideanSpace.single (w i) 1)

-- DEF:
/-- The injective tensor norm: the supremum of scalar evaluations over
independent covectors in the Euclidean dual unit ball (Definition 3.12,
case A = ℝ, with the equivalent unit-ball convention). -/
def scalarTensorNorm {d k : ℕ} (x : Tensor d k) : ℝ :=
  sSup {z : ℝ | ∃ ℓ : Fin k → Space d →L[ℝ] ℝ,
    (∀ i, ‖ℓ i‖ ≤ 1) ∧ z = |scalarEvaluation x ℓ|}

-- DEF:
/-- The factorial-normalized scalar sequence c_k. -/
def c {d : ℕ} (γ : BVPath d) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Nat.factorial (k + 1) : ℝ) *
      scalarTensorNorm (signature γ (k + 1))

end HamblyLyons
