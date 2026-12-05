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
Introduction "测量站要将两个按大小排列的系数与两项观测配对。工程师想知道同序配对是否比逆序配对产生更大的乘积和。\n\n题面给出 a ≤ b 与 u ≤ v。把两种配对结果的差整理成 (b-a)(v-u)，就能利用排序假设。"

Statement (a b u v : ℝ) (hab : a ≤ b) (huv : u ≤ v) : a*v+b*u ≤ a*u+b*v := by
  Hint "先写出两个差 b-a、v-u 的非负证明。"
  Hint (hidden := true) "将 `mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv)` 作为额外事实交给 `nlinarith`。"
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv)]

Conclusion "交换一对逆序的配对不会降低同序乘积和。这是分析更长排序列时常用的局部交换思路。"
