import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 4
Title "将字符串视作位置函数"
Introduction "通信站希望为长度固定的消息建立编码表。每个位置可以选 q 种字符，消息共有 k 个位置。\n\nLean 用 `Fin k → Fin q` 表示这样的字串：每个位置对应一个字符。这是有限函数类型的计数问题。"

Statement (k q : ℕ) : Fintype.card (Fin k → Fin q) = q^k := by
  Hint "对函数类型使用 `Fintype.card_fun`，再计算定义域和值域的基数。"
  Hint (hidden := true) "试用 `simp`。"
  simp

Conclusion "各位置可以独立选择，因而消息数为 q^k。长度为零时恰有一个空字串；这也符合自然数零次幂的定义。"

/-- 有限函数的数目来自各输入位置的独立选择。 -/
TheoremDoc Fintype.card_fun as "Fintype.card_fun" in "有限计数"
NewTheorem Fintype.card_fun
