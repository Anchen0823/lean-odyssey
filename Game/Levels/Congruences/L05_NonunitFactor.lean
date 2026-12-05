import Game.Metadata
import Mathlib.Data.Nat.ModEq

World "Congruences"
Level 5
Title "不能随意约去共同因子"
Introduction "工程师想像处理普通等式那样，在模 6 的同余式中约去共同因子 2。档案员找来 1 与 4 作为检验用例。\n\n这关要同时核验：乘上 2 后两个数同余，原来的两个数却不同余。对于这种没有未知变量的可判定命题，`decide` 可以通过计算产生证明。"

Statement : 2 * 1 ≡ 2 * 4 [MOD 6] ∧ ¬ (1 ≡ 4 [MOD 6]) := by
  Hint "先算乘法前后各自的余数。为什么第一个同余成立、第二个不成立？"
  Hint (hidden := true) "这是封闭的可判定命题，可以用 `decide` 一次核验两项。"
  decide

Conclusion "2 与 8 模 6 同余，而 1 与 4 不同余。乘以一个与模数不互素的因子可能合并原本不同的余数类，因而不能随意约分。"

/-- decide 通过已验证的可判定实例计算封闭命题的真值。 -/
TacticDoc decide
NewTactic decide
