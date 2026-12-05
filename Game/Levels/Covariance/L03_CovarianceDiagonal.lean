import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 3
Title "自己与自己的协方差"
Introduction "测量师将同一个收益变量 X 放在协方差公式的两个位置，想知道所得结果和此前计算的方差是否相同。\n\n协方差使用两个中心化变量的乘积。当两个变量相同时，乘积就变成一个偏差的平方。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : P.cov X X = P.variance X := by
  Hint "展开协方差和方差，观察两个被积变量的差别。"
  Hint (hidden := true) "用 `simp [FiniteLaw.cov, FiniteLaw.variance, pow_two]`。"
  simp [FiniteLaw.cov, FiniteLaw.variance, pow_two]

Conclusion "方差是协方差在两个输入相同时的特例。这项联系能帮助你用协方差的代数规律推导新的方差公式。"
