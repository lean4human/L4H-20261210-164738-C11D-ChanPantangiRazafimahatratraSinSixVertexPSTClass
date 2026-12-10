import Mathlib

open scoped Matrix.Norms.Operator

/-- The real skew-adjacency matrix of a finite simple unweighted oriented graph. -/
def SixVertexPST.IsOrientedAdjacency {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ x, A x x = 0) ∧ (∀ x y, A y x = -A x y) ∧
    (∀ x y, A x y = 0 ∨ A x y = 1 ∨ A x y = -1)

/-- All destinations of positive-time perfect state transfer from a. -/
noncomputable def SixVertexPST.completeClass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b =>
    ∃ t : ℝ, 0 < t ∧ |(NormedSpace.exp (t • A)) b a| = 1

/-- Chan–Pantangi–Razafimahatratra–Sin, arXiv:2510.09873v2, Section 1. -/
def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n),
    SixVertexPST.IsOrientedAdjacency A ∧ (SixVertexPST.completeClass A a).card = 6
