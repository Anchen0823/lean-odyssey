import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 1
Title "何时一个自然数系数消失"
Introduction "神殿的计算器不再使用普通实数，而在某个环 R 中执行运算。`CharP R p` 表示环具有特征 p，具体描述自然数嵌入环后何时为零。\n\n题面的 `(n:R)` 表示将自然数 n 转为 R 中的元素。若 p 整除 n，这个元素应当为零。"

Statement (R : Type*) [Ring R] (p n : ℕ) [CharP R p] (h : p ∣ n) : (n:R)=0 := by
  Hint "`CharP.cast_eq_zero_iff R p n` 将自然数的像为零与 p∣n 联系起来。"
  Hint (hidden := true) "`exact (CharP.cast_eq_zero_iff R p n).mpr h`。"
  exact (CharP.cast_eq_zero_iff R p n).mpr h

Conclusion "环的特征决定哪些自然数系数会消失。利用 CharP 的刻画，可以将环中的等式转为自然数整除问题。"

/-- 记录哪些自然数系数在环中等于零。 -/
DefinitionDoc CharP as "CharP" in "环的特征与幂映射"

/-- 自然数系数消失当且仅当它是特征的倍数。 -/
TheoremDoc CharP.cast_eq_zero_iff as "CharP.cast_eq_zero_iff" in "环的特征与幂映射"
NewDefinition CharP
NewTheorem CharP.cast_eq_zero_iff
