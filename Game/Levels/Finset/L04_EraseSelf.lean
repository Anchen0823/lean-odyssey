import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 4
Title "被删除的元素"
Introduction "证明从 s 删除 a 后，a 已经不在其中。\n\n`a ∉ t` 是“假设 a 属于 t，就能推出 False”。还会用到 `rfl`，它是“一个东西等于它自己”的证明。比如 `rfl` 可以证明 `3 = 3`。稍后遇到要求 `a = a` 的地方，就能交出它。 [写法速查](/odyssey-review/syntax.html#negation)\n\n相关练习：[拆开删除后的成员条件](../finset/3)。"

Statement (s : Finset ℕ) (a : ℕ) : a ∉ s.erase a := by
  Hint "输入 `intro ha`，暂时假设 a 仍在删除后的集合中。现在要从这个假设推出矛盾，目标会变成 False。"
  intro h
  Hint "`Finset.mem_erase.mp {h}` 给出两个同时成立的条件。像拆开一对证据那样，输入 `rcases Finset.mem_erase.mp {h} with ⟨hne, hmem⟩`，看看第一项的类型。"
  rcases Finset.mem_erase.mp h with ⟨hne, hmem⟩
  Hint "{hne} 的类型是 a ≠ a，也就是 (a = a) → False。要得到 False，把 a = a 的证明交给它。这个证明正是 `rfl`。输入 `exact {hne} rfl`。"
  Hint (hidden := true) "空格表示把右边的证明传给左边。"
  exact hne rfl

Conclusion "任何数都等于自己，因而不可能满足删除条件中的自不等。"

NewTactic rfl
