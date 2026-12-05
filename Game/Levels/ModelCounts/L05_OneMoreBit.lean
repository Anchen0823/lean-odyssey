import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 5
Title "多加入一个二进制位"
Introduction "不直接枚举比特串，证明每加一个位置，可编码的消息数就翻倍。\n\n相关练习：[将字符串视作位置函数](../modelcounts/4)。"

Statement (k : ℕ) : Fintype.card (Fin (k+1) → Bool) = 2*Fintype.card (Fin k → Bool) := by
  Hint "将两边的类型基数转化为自然数的幂。输入 `simp [pow_succ,Nat.mul_comm]`。"
  Hint (hidden := true) "从 pow_succ 得到新增位置的贡献。"
  simp [pow_succ,Nat.mul_comm]

Conclusion "每个已有消息都产生两个后继。"

/-- 交换自然数乘积的两个因子。 -/
TheoremDoc Nat.mul_comm as "Nat.mul_comm" in "有限集合"

/-- 只有假和真两种可能取值的布尔类型。 -/
DefinitionDoc Bool as "Bool" in "逻辑与等式"

/-- 两个布尔构造子的值不同。 -/
TheoremDoc Bool.false_ne_true as "Bool.false_ne_true" in "二进制编码"
NewDefinition Bool
NewTheorem Nat.mul_comm Bool.false_ne_true
