import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Prod

World "LinearMaps"
Level 8
Title "挑战：坐标和映射的核"
Introduction "独立求出把两个坐标相加的线性映射的核，给出平面中的直线方程。"

Statement (p : ℝ × ℝ) : p ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) ↔ p.1 = -p.2 := by
  change p.1 + p.2 = 0 ↔ p.1 = -p.2
  exact add_eq_zero_iff_eq_neg

Conclusion "这个核是直线 y = -x。抽象的核成员关系已还原为具体坐标条件。"

/-- 在加法群中，x+y=0 当且仅当 x=-y。 -/
TheoremDoc add_eq_zero_iff_eq_neg as "add_eq_zero_iff_eq_neg" in "线性代数与矩阵"
NewTheorem add_eq_zero_iff_eq_neg
