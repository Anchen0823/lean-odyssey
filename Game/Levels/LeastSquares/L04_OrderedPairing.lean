import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 4
Title "给两个排序列配对"
Introduction "比较同序配对与逆序配对的乘积和。\n\n相关练习：[何时达到点积上界](../leastsquares/3)。"

Statement (a b u v : ℝ) (hab : a ≤ b) (huv : u ≤ v) : a*v+b*u ≤ a*u+b*v := by
  Hint "把两种配对的差写成两个相邻差的积。输入 `nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv)]`。"
  Hint (hidden := true) "两个差均非负。"
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv)]

Conclusion "交换一对逆序项能分析更长的排序配对。"
