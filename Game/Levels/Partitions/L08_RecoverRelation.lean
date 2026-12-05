import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 8
Title "挑战：从同一组块恢复关系"
Introduction "两位档案员分别使用 r、s 对同一批物品分类，最终得到完全相同的类族。现在需要核验他们原先的等价关系是否逐点一致。\n\n这是独立挑战。请证明任意 x、y 在两套关系中的等价性相同。"

Statement {α : Type*} (r s : Setoid α) (h : r.classes = s.classes) (x y : α) : r x y ↔ s x y := by
  rw [r.rel_iff_exists_classes, s.rel_iff_exists_classes, h]

Conclusion "利用同块刻画，两个关系都能改写为关于共同类族的命题；类族相等保证两种判断一致。"

/-- 两个等价关系相等当且仅当它们的块族相同。 -/
TheoremDoc Setoid.classes_inj as "Setoid.classes_inj" in "集合与划分"
NewTheorem Setoid.classes_inj
