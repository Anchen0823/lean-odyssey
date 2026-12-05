import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 6
Title "计算两种结果的收益"
Introduction "气象站用一枚偏币模拟运输结果：零号结果的概率为 p、收益为 u；另一结果的概率为 1-p、收益为 v。\n\n题面用 `FiniteLaw.twoPoint` 构造分布，并用一个 if 表达式指定两种收益。将有限期望展开成两个样本项，核验加权平均公式。"

Statement (p u v : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).mean (fun i => if i=0 then u else v) = p*u+(1-p)*v := by
  Hint "展开 mean 与 twoPoint，注意样本类型只有 0、1 两个下标。"
  Hint (hidden := true) "用 `simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]` 将求和化为两项。"
  simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]

Conclusion "两点分布的期望为 pu+(1-p)v。它是概率加权的收益，而不是默认两种结果等可能时的算术平均。"
