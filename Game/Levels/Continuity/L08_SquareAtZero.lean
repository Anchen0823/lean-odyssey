import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 8
Title "挑战：平方函数在零点连续"
Introduction "导航仪改用平方读数。它不再是固定倍率的线性变换，但工程师仍然希望证明它在零点连续。\n\n这是独立挑战。请从题面出发构造适当的输入半径，并严格验证输出误差条件。"

Statement : ContinuousAt (fun x : ℝ => x^2) 0 := by
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨min 1 ε, lt_min (by norm_num) he, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero] at hx
  have small := lt_of_lt_of_le hx (min_le_left _ _)
  have close := lt_of_lt_of_le hx (min_le_right _ _)
  change dist (x^2) (0^2) < ε
  simp only [Real.dist_eq, zero_pow (by decide : 2 ≠ 0), sub_zero, abs_of_nonneg (sq_nonneg x)]
  have hsq := mul_le_mul_of_nonneg_left (le_of_lt small) (abs_nonneg x)
  rw [← sq, sq_abs, mul_one] at hsq
  exact lt_of_le_of_lt hsq close

Conclusion "选择 min 1 ε 可以同时控制输入的局部大小与所需精度。先把非线性表达式约束在一个易处理的区域，再估计误差，是处理非线性连续性的常用方法。"

/-- 取两个半径中较小的一个，同时满足两个上界。 -/
DefinitionDoc Min.min as "Min.min" in "极限与微积分"

/-- 一个数小于两个数的最小值，当且仅当它分别小于这两个数。 -/
TheoremDoc lt_min as "lt_min" in "度量与连续性"

/-- 两个半径的最小值不超过左边的半径。 -/
TheoremDoc min_le_left as "min_le_left" in "度量与连续性"

/-- 两个半径的最小值不超过右边的半径。 -/
TheoremDoc min_le_right as "min_le_right" in "度量与连续性"

/-- 把严格小于和小于等于连接成一个严格上界。 -/
TheoremDoc lt_of_lt_of_le as "lt_of_lt_of_le" in "度量与连续性"

/-- 零的正整数次幂等于零。 -/
TheoremDoc zero_pow as "zero_pow" in "度量与连续性"

/-- 实数的绝对值非负。 -/
TheoremDoc abs_nonneg as "abs_nonneg" in "度量与连续性"

/-- 绝对值的平方等于原数的平方。 -/
TheoremDoc sq_abs as "sq_abs" in "度量与连续性"

/-- 严格上界也给出非严格上界。 -/
TheoremDoc le_of_lt as "le_of_lt" in "度量与连续性"

/-- 用同一个非负数左乘不等式的两端，方向保持。 -/
TheoremDoc mul_le_mul_of_nonneg_left as "mul_le_mul_of_nonneg_left" in "度量与连续性"

/-- 二次幂等于原数与自身相乘。 -/
TheoremDoc sq as "sq" in "度量与连续性"
NewTheorem lt_min min_le_left min_le_right lt_of_lt_of_le zero_pow abs_nonneg sq_abs le_of_lt mul_le_mul_of_nonneg_left sq
NewDefinition Min.min
