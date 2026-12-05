import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 5
Title "误差放大三倍"
Introduction "工程师把导航仪的放大倍率调为 3，输出变成 3x。为了仍满足同样的输出精度，输入就必须控制得更严格。\n\n先把 ε 除以放大倍率得到输入半径，再核验半径为正。接下来通过乘法的绝对值公式把输出误差与输入误差相连。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => 3*x) a := by
  Hint "选择 ε / 3，并使用 he : 0 < ε 证明这个半径为正。"
  Hint (hidden := true) "将输出差 `3*x - 3*a` 写成 `3*(x-a)`，借助 `abs_mul` 和正数的绝对值性质。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε/3, by linarith, ?_⟩
  intro x hx
  Hint "已有输入界 {hx}。将输出距离改成输入距离的三倍，再利用这份严格不等式。"
  rw [Real.dist_eq] at hx ⊢
  change |3*x-3*a| < ε
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith

Conclusion "对于三倍放大，δ = ε / 3 足够。先由输出容差反推输入容差，再证明误差传播规律，是连续性证明中常见的设计过程。"

/-- 两个数乘积的绝对值等于绝对值的乘积。 -/
TheoremDoc abs_mul as "abs_mul" in "度量与连续性"

/-- 对具体整数、实数等规范化并验证数值等式或不等式。 -/
TacticDoc norm_num

/-- 将同一左因子的两个乘积之差写成因子与差的乘积。 -/
TheoremDoc mul_sub as "mul_sub" in "度量与连续性"
NewTactic norm_num
NewTheorem abs_mul mul_sub
