import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 7
Title "为递减倒数列选阈值"
Introduction "给出一个自然数阈值，使每个后续倒数都落入指定误差内。"

Statement : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
  Hint "用阿基米德性质找一个大于 1 / ε 的自然数。"
  Hint (hidden := true) "div_lt_iff₀ 可将两个分式不等式化为乘法比较。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have bound : (1 : ℝ) / ε < (n : ℝ) + 1 := by
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  change dist (1 / ((n : ℝ) + 1)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hnpos, mul_comm]
  exact (div_lt_iff₀ he).mp bound

Conclusion "阈值可以随 ε 缩小而变大，这正是非恒定数列的情形。"

/-- 在给定实数的右侧选取一个自然数。 -/
TheoremDoc exists_nat_gt as "exists_nat_gt" in "极限与级数"

/-- 沿标准数值类型转换，把已知不等式用于转换后的目标。 -/
TacticDoc exact_mod_cast

/-- 按表达式的结构证明正性或非负性。 -/
TacticDoc positivity
NewTactic exact_mod_cast positivity

/-- 一个数减零等于它自身。 -/
TheoremDoc sub_zero as "sub_zero" in "极限与级数"

/-- 正数的绝对值等于原数。 -/
TheoremDoc abs_of_pos as "abs_of_pos" in "极限与级数"

/-- 分母为正时，可以将严格上界改写为乘法不等式。 -/
TheoremDoc div_lt_iff₀ as "div_lt_iff₀" in "极限与级数"

/-- 交换实数乘积中的因子。 -/
TheoremDoc mul_comm as "mul_comm" in "极限与级数"
NewTheorem exists_nat_gt sub_zero abs_of_pos div_lt_iff₀ mul_comm
