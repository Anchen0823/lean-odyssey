import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 4
Title "将字符串视作位置函数"
Introduction "长度为 k 的字由一个给各位置分配字符的函数表示。计算 q 个字符能形成的字数。\n\n相关练习：[允许某一字段为空](../modelcounts/3)。"

Statement (k q : ℕ) : Fintype.card (Fin k → Fin q) = q^k := by
  Hint "给每个位置独立选择一种字符。输入 `simp`。"
  Hint (hidden := true) "函数类型的基数公式是 Fintype.card_fun。"
  simp

Conclusion "零长度的字只有一个。"

/-- 有限函数的数目来自各输入位置的独立选择。 -/
TheoremDoc Fintype.card_fun as "Fintype.card_fun" in "有限集合"
NewTheorem Fintype.card_fun
