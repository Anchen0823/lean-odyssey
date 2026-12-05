import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 4
Title "固定和时的下界"
Introduction "船的两个储水舱需要分配总量为 1 的水。测量师用平方和作为衡量分配不均的指标，猜想最小值是 1/2。\n\n已知 `x + y = 1`。先用约束将 y 表示成 x 的函数，再考虑 x 偏离中点 1/2 的平方。"

Statement (x y : ℝ) (hs : x + y = 1) : (1 : ℝ) / 2 ≤ x ^ 2 + y ^ 2 := by
  Hint "先从 x + y = 1 得出 y = 1 - x，将它代入目标。"
  Hint (hidden := true) "试试 `have hy : y = 1 - x := by linarith`，然后 `rw [hy]`，最后考虑 `sq_nonneg (x - 1 / 2)`。"
  have hy : y = 1 - x := by linarith
  rw [hy]
  nlinarith [sq_nonneg (x - 1 / 2)]

Conclusion "平方和的下界得到证明。`linarith` 处理线性约束，`rw` 将等式代入目标，最后借助平方非负完成非线性推理。"

NewTactic linarith rw
