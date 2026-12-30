module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Erdos293

/-- Ordered, positive, distinct denominators, exactly $k$ terms, with reciprocal sum $1$. -/
def Decomposition (k : ℕ) (ns : List ℕ) : Prop :=
  ns.length = k ∧
  (∀ n ∈ ns, 1 ≤ n) ∧
  ns.Pairwise (fun a b => a < b) ∧
  (ns.map (fun n => (1 : ℚ) / (n : ℚ))).sum = 1

/-- The denominator $m$ occurs in a $k$-term decomposition. The tuple may depend on $m$. -/
def Occurs (k m : ℕ) : Prop :=
  ∃ ns : List ℕ, Decomposition k ns ∧ m ∈ ns

/-- Relational specification of $m = v(k)$, with the essential restriction $m > 1$.
This does not assert existence for arbitrary $k$. -/
def IsFirstMissing (k m : ℕ) : Prop :=
  1 < m ∧ ¬ Occurs k m ∧
  ∀ j : ℕ, 1 < j → j < m → Occurs k j

/-- The complementary classical bound $\log\log v(k)\ll k$ [BvD, Appendix A]. -/
theorem erdos_293.upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ k : ℕ, K ≤ k → ∃ m : ℕ, IsFirstMissing k m ∧
        (m : ℝ) ≤ Real.exp (Real.exp (C * (k : ℝ))) := by
  sorry

end Erdos293
