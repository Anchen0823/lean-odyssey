import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 4
Title "固定和时的下界"
Introduction "x 与 y 的和为 1。通过代换把二元问题化成一元问题。\n\n若要先证明一条等式，写 `have hy : y = 1 - x := by linarith`。冒号后是你要的等式，`by` 后是证明方法；`linarith` 会组合已有的线性关系。有了 hy，输入 `rw [hy]` 就会在目标里用等式右侧替换左侧。\n\n相关练习：[从平方读出不等式](../algebra/3)。"

Statement (x y : ℝ) (hs : x + y = 1) : (1 : ℝ) / 2 ≤ x ^ 2 + y ^ 2 := by
  Hint "先写出 y 等于什么，再考虑 x 偏离一半的平方。输入 `have hy : y = 1 - x := by linarith`。"
  Hint (hidden := true) "先用 linarith 得到 y = 1 - x，代换后考虑 (x - 1/2)²。"
  have hy : y = 1 - x := by linarith
  Hint "左侧现在有等式 {hy}。输入 `rw [{hy}]`，看看目标里的 y 被替换成了什么。"
  rw [hy]
  Hint (strict := true) "把含乘法的等式或不等式与已有条件一起整理。方括号中的事实也参与计算。输入 `nlinarith [sq_nonneg (x - 1 / 2)]`。"
  nlinarith [sq_nonneg (x - 1 / 2)]

Conclusion "代换让约束直接进入目标，平方非负给出最小值。"

NewTactic linarith rw
