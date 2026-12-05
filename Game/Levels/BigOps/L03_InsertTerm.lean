import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 3
Title "插入新指标"
Introduction "又有一艘尚未登记的船 a 到港。管理员知道旧清单 s 的总货量，希望在不重新统计所有船的情况下更新账目。\n\n`ha : a ∉ s` 是关键：只有新指标原本不存在时，插入操作才会增加一项。"

Statement (s : Finset Nat) (a : Nat) (ha : a ∉ s) (f : Nat → Nat) : (∑ i ∈ insert a s, f i) = f a + ∑ i ∈ s, f i := by
  Hint "找到能将插入后的求和拆成新项和旧和的定理。检查它为什么需要 ha。"
  Hint (hidden := true) "用 `rw [Finset.sum_insert ha]` 将左侧的求和改写。"
  rw [Finset.sum_insert ha]

Conclusion "账目更新只需加上新船的货量。如果去掉 `a ∉ s`，插入已有元素不会改变集合，却可能让右侧重复计算，这就是引理需要该条件的原因。"

/-- 插入未出现的指标后，将它的函数值加到旧和上。 -/
TheoremDoc Finset.sum_insert as "Finset.sum_insert" in "有限和与计数"
NewTheorem Finset.sum_insert
