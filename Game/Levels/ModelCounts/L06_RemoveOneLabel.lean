import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 6
Title "删除一个指定编号"
Introduction "入口的 n+1 个编号中，有一个指定编号 a 因维修而暂时不能使用。档案员想重新统计合法编号。\n\n`{i : Fin (n+1) // i ≠ a}` 是带有不等条件的子类型。其补集只包含 a，因此恰好排除一个元素。"

Statement (n : ℕ) (a : Fin (n+1)) : Fintype.card {i : Fin (n+1) // i ≠ a} = n := by
  Hint "使用 `Fintype.card_subtype_compl`，将合法子类型的基数与被禁止的子类型联系起来。"
  Hint (hidden := true) "先 `rw [Fintype.card_subtype_compl (fun i : Fin (n+1) => i=a)]`，再用 `simp`。"
  rw [Fintype.card_subtype_compl (fun i : Fin (n+1) => i=a)]
  simp

Conclusion "不必知道被禁止的编号具体是多少。只要它属于原编号类型且仅排除这一项，剩余选择数就是 n。"

/-- 从全集的基数减去被删子类型的基数。 -/
TheoremDoc Fintype.card_subtype_compl as "Fintype.card_subtype_compl" in "有限集合"
NewTheorem Fintype.card_subtype_compl
