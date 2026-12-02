import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 5
Title "不能随意约去共同因子"
Introduction "检查模 6 的一个具体反例，找出约去因子 2 时丢掉的信息。"

Statement : 2 * 1 ≡ 2 * 4 [MOD 6] ∧ ¬ (1 ≡ 4 [MOD 6]) := by
  Hint "分别计算乘法前后的余数，留意 2 与 6 有共同因子。"
  Hint (hidden := true) "decide 可以核对这两个具体的可判定命题。"
  decide

Conclusion "原式同余，去掉共同因子后却得到不同余的两个数。"

/-- decide 通过已验证的可判定实例计算封闭命题的真值。 -/
TacticDoc decide
NewTactic decide
