import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 5
Title "多加入一个二进制位"
Introduction "通信站考虑将消息长度从 k 位增加到 k+1 位。工程师希望核验容量究竟增加多少，而不必枚举所有位串。\n\n`Bool` 只有两个值。新增位置有两种选择，可以分别接在每个已有消息后面。"

Statement (k : ℕ) : Fintype.card (Fin (k+1) → Bool) = 2*Fintype.card (Fin k → Bool) := by
  Hint "先将两个有限函数类型的基数化为 2 的幂。"
  Hint (hidden := true) "使用 `simp [pow_succ,Nat.mul_comm]`。"
  simp [pow_succ,Nat.mul_comm]

Conclusion "增加一位会让固定长度的二进制消息数翻倍。这个递推规律解释了为什么编码容量随位数指数增长。"

/-- 交换自然数乘积的两个因子。 -/
TheoremDoc Nat.mul_comm as "Nat.mul_comm" in "有限集合"

/-- 只有假和真两种可能取值的布尔类型。 -/
DefinitionDoc Bool as "Bool" in "逻辑与等式"

/-- 两个布尔构造子的值不同。 -/
TheoremDoc Bool.false_ne_true as "Bool.false_ne_true" in "二进制编码"
NewDefinition Bool
NewTheorem Nat.mul_comm Bool.false_ne_true
