import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 8
Title "挑战：从同一组块恢复关系"
Introduction "给定两个划分的块族相同，证明每对元素在两种关系中是否等价也相同。\n\n块族相同是集合等式，结论则比较任意两点之间的关系。 需要回看相关练习时，可打开[后处理使划分变粗](../partitions/7)。"

Statement {α : Type*} (r s : Setoid α) (h : r.classes = s.classes) (x y : α) : r x y ↔ s x y := by
  rw [r.rel_iff_exists_classes, s.rel_iff_exists_classes, h]

Conclusion "类的集合已包含关系的全部信息。"

/-- 两个等价关系相等当且仅当它们的块族相同。 -/
TheoremDoc Setoid.classes_inj as "Setoid.classes_inj" in "集合与划分"
NewTheorem Setoid.classes_inj
