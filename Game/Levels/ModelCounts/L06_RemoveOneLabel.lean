import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 6
Title "删除一个指定编号"
Introduction "从 n+1 个编号中禁止一个任意指定编号，计算剩余合法元素数。\n\n相关练习：[多加入一个二进制位](../modelcounts/5)。"

Statement (n : ℕ) (a : Fin (n+1)) : Fintype.card {i : Fin (n+1) // i ≠ a} = n := by
  Hint "被删除的子类型只有一个元素。输入 `rw [Fintype.card_subtype_compl (fun i : Fin (n+1) => i=a)]`。"
  Hint (hidden := true) "使用 Fintype.card_subtype_compl。"
  rw [Fintype.card_subtype_compl (fun i : Fin (n+1) => i=a)]
  Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
  simp

Conclusion "每次禁止一个不同的标签，合法选择就少一个。"

/-- 从全集的基数减去被删子类型的基数。 -/
TheoremDoc Fintype.card_subtype_compl as "Fintype.card_subtype_compl" in "有限集合"
NewTheorem Fintype.card_subtype_compl
