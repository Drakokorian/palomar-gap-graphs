module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Gap
/-- A numerical semigroup contains zero, is additively closed and has finite complement. -/
def Numerical (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧ Sᶜ.Finite

/-- Vertices of the unoriented gap graph. -/
abbrev Missing (S : Set ℕ) := {a : ℕ // a ∉ S}

/-- Distinct gaps are adjacent when their absolute difference belongs to S.
Integer subtraction before taking absolute value implements either signed difference. -/
def Adjacent (S : Set ℕ) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a : ℤ) - b).natAbs ∈ S

/-- An arbitrary graph isomorphism forces equality of the semigroups, in every genus. -/
theorem original (S T : Set ℕ) (hS : Numerical S) (hT : Numerical T)
    (e : Missing S ≃ Missing T)
    (hadj : ∀ a b : Missing S, Adjacent S a b ↔ Adjacent T (e a) (e b)) :
    S = T := by sorry
end Gap
