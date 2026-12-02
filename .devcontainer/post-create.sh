#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Fetch just the transitive closure of the modules used in this course.
modules=(
  Mathlib.Algebra.Order.BigOperators.Group.Finset
  Mathlib.Algebra.BigOperators.Ring.Finset
  Mathlib.Data.Fintype.BigOperators
  Mathlib.Algebra.BigOperators.Fin
  Mathlib.Order.Setoid.Partition
  Mathlib.Logic.Equiv.Set
  Mathlib.Algebra.Order.BigOperators.Ring.Finset
  Mathlib.Tactic.FieldSimp
  Mathlib.Data.Fintype.Powerset
  Mathlib.Data.Finset.Prod
  Mathlib.Logic.Equiv.Fin.Basic
  Mathlib.Topology.MetricSpace.Contracting
  Mathlib.Analysis.SpecificLimits.Normed
  Mathlib.Topology.Algebra.InfiniteSum.Real
  Mathlib.LinearAlgebra.Matrix.Determinant.Basic
  Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
  Mathlib.SetTheory.Cardinal.Finite
  Mathlib.GroupTheory.GroupAction.Quotient
  Mathlib.Data.Nat.Prime.Basic
  Mathlib.GroupTheory.Index
  Mathlib.Data.Bool.Basic
  Mathlib.Data.Nat.Basic
  Mathlib.LinearAlgebra.Lagrange
  Mathlib.Data.Nat.Bits
  Mathlib.Basic.Real.Basic
  Mathlib.Data.Finset.Basic
  Mathlib.Data.Finset.Card
  Mathlib.Data.Nat.GCD.Basic
  Mathlib.Data.Nat.ModEq
  Mathlib.Data.Nat.Factors
  Mathlib.Data.Nat.Fib.Basic
  Mathlib.FieldTheory.Finite.Basic
  Mathlib.Data.Nat.Prime.Infinite
  Mathlib.Algebra.Polynomial.Roots
  Mathlib.LinearAlgebra.Basis.Basic
  Mathlib.LinearAlgebra.Dimension.StrongRankCondition
  Mathlib.RingTheory.Ideal.Quotient.Basic
  Mathlib.RingTheory.Ideal.Span
  Mathlib.Data.Nat.Choose.Sum
  Mathlib.Data.Finset.Powerset
  Mathlib.Tactic.NormNum
  Mathlib.LinearAlgebra.Matrix.Notation
  Mathlib.LinearAlgebra.Matrix.ToLin
  Mathlib.Tactic.FinCases
  Mathlib.Topology.Instances.Real.Lemmas
  Mathlib.Analysis.Calculus.Deriv.Pow
  Mathlib.Analysis.Calculus.Deriv.Comp
  Mathlib.Analysis.Calculus.Deriv.Mul
  Mathlib.Analysis.Calculus.Deriv.Add
  Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
  Mathlib.Analysis.SpecialFunctions.Integrals.Basic
  Mathlib.Analysis.SpecificLimits.Basic
  Mathlib.Algebra.Group.Subgroup.Ker
  Mathlib.Algebra.Group.Prod
  Mathlib.Tactic.Use
  Mathlib.Tactic.LinearCombination
  Mathlib.Tactic.Linarith
  Mathlib.Tactic.Ring
  Mathlib.Tactic.Positivity
  Mathlib.Data.Set.Basic
  Mathlib.Data.Set.Image
  Mathlib.Algebra.Group.Int.Defs
  Mathlib.Algebra.Module.LinearMap.Prod
  Mathlib.Algebra.Module.Submodule.Ker
  Mathlib.LinearAlgebra.Prod
  Mathlib.Logic.Function.Basic
  Mathlib.Algebra.BigOperators.Group.Finset.Basic
)
lake exe cache get "${modules[@]}"
lake build
