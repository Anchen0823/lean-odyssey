import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 7
Title "为递减倒数列选阈值"
Introduction "远处的信号每次按 `1 / (n + 1)` 衰减。工程师要证明它可以小到任意指定的正误差，而不只是看起来越来越小。\n\n这里 n 是自然数，分母中的 `(n : ℝ)` 是转为实数后的值。先将所需分式不等式转换成下标要求，再用阿基米德性质选取自然数阈值。"

Statement : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
  Hint "用 `exists_nat_gt (1 / ε)` 取得 N，使 1 / ε 小于 N 的实数值。对 n ≥ N，先将下标关系转换到实数上。"
  Hint (hidden := true) "利用 `positivity` 证明分母为正；将距离改成绝对值，再用 `div_lt_iff₀` 处理正分母的不等式。"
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

Conclusion "倒数趋零的关键是能为任意 ε > 0 选到足够大的自然数。`exact_mod_cast` 处理自然数到实数的转换；使用除法不等式时，别忘了先证明分母为正。"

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
