import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Prod

World "LinearMaps"
Level 8
Title "挑战：坐标和映射的核"
Introduction "高塔的最后一台设备只报告平面坐标的和。输入为 p，输出是两个坐标相加；工程师想在平面上标出所有无法被它测出的位移。\n\n这是独立挑战。请使用本世界学到的核与线性映射知识，证明题面给出的坐标刻画。"

Statement (p : ℝ × ℝ) : p ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) ↔ p.1 = -p.2 := by
  change p.1 + p.2 = 0 ↔ p.1 = -p.2
  exact add_eq_zero_iff_eq_neg

Conclusion "坐标和映射的核是直线 y = -x。抽象的核可以通过具体方程求出；之后学习矩阵、维数与投影时，将继续研究这种信息损失。"

/-- 在加法群中，x+y=0 当且仅当 x=-y。 -/
TheoremDoc add_eq_zero_iff_eq_neg as "add_eq_zero_iff_eq_neg" in "线性代数与矩阵"
NewTheorem add_eq_zero_iff_eq_neg
