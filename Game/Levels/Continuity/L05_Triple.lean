import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 5
Title "误差放大三倍"
Introduction "已知输出变化是输入变化的三倍。反推能满足给定误差的输入半径。\n\n`norm_num` 可验证具体数值的等式或不等式。例如实数目标 `0 < 3` 可以用这一条命令完成；在另一个证明项里也能写 `by norm_num`。\n\n相关练习：[绝对值函数连续](../continuity/4)。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => 3*x) a := by
  Hint "选择 ε / 3，使用乘积绝对值的公式。输入 `apply Metric.continuousAt_iff.mpr`。"
  Hint (hidden := true) "将 3*x-3*a 写成 3*(x-a)，再用 abs_mul。"
  apply Metric.continuousAt_iff.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨{ε}/3, by linarith, ?_⟩`。"
  refine ⟨ε/3, by linarith, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x hx`。"
  intro x hx
  Hint "已有输入界 {hx}。把输出差改写为 3 与输入差的乘积，就可以使用它。输入 `rw [Real.dist_eq] at {hx} ⊢`。"
  rw [Real.dist_eq] at hx ⊢
  Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change |3*{x}-3*a| < {ε}`。"
  change |3*x-3*a| < ε
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]`。"
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
  Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith`。"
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
