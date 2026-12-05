import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 6
Title "计算两种结果的收益"
Introduction "零号结果收益 u，另一结果收益 v。把抽象期望写成参数公式。\n\n相关练习：[逐点优势与平均优势](../expectation/5)。"

Statement (p u v : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).mean (fun i => if i=0 then u else v) = p*u+(1-p)*v := by
  Hint "枚举两个样本点。输入 `simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]`。"
  Hint (hidden := true) "Fin.sum_univ_two 把和写成零号、一号的两项。"
  simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]

Conclusion "相同收益可以在不同概率下作加权比较。"
