import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 4
Title "交集投影到右侧"
Introduction "子集包含要求对每个元素传递成员关系。\n\n`s ⊆ t` 要求你接收一个元素和它属于 s 的证明，再证明它属于 t。`intro x hx` 一行连取两个名字，相当于先输入 `intro x` 再输入 `intro hx`。\n\n相关练习：[把成员送入并集](../sets/3)。"

Statement (s t : Set ℕ) : s ∩ t ⊆ t := by
  Hint "引入任意元素与交集假设，再选投影。输入 `intro x hx`。"
  Hint (hidden := true) "若 hx : x ∈ s ∩ t，目标需要 hx.2。"
  intro x hx
  Hint (strict := true) "对照左栏与目标。`{hx}.2` 的类型正好是要交出的结论。输入 `exact {hx}.2`。"
  exact hx.2

Conclusion "子集关系是一条逐元素的蕴含。"
