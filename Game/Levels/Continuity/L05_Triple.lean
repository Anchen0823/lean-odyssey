import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 5
Title "误差放大三倍"
Introduction "已知输出变化是输入变化的三倍。反推能满足给定误差的输入半径。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => 3*x) a := by
  Hint "选择 ε / 3，使用乘积绝对值的公式。"
  Hint (hidden := true) "将 3*x-3*a 写成 3*(x-a)，再用 abs_mul。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε/3, by linarith, ?_⟩
  intro x hx
  Hint "已有输入界 {hx}。把输出差改写为 3 与输入差的乘积，就可以使用它。"
  rw [Real.dist_eq] at hx ⊢
  change |3*x-3*a| < ε
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith

Conclusion "斜率越大，达到相同精度时需要的输入控制越严格。"

/-- 两个数乘积的绝对值等于绝对值的乘积。 -/
TheoremDoc abs_mul as "abs_mul" in "度量与连续性"

/-- 对具体整数、实数等规范化并验证数值等式或不等式。 -/
TacticDoc norm_num

/-- 将同一左因子的两个乘积之差写成因子与差的乘积。 -/
TheoremDoc mul_sub as "mul_sub" in "度量与连续性"
NewTactic norm_num
NewTheorem abs_mul mul_sub
