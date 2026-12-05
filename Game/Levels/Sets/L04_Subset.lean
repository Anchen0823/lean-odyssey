import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 4
Title "交集投影到右侧"
Introduction "港口要求所有同时位于 s 和 t 的船只都登记到 t 的清单中。我们不必知道船只有多少，只需说明任意一艘符合交集条件的船也符合 t 的条件。\n\n`s ⊆ t` 的含义是：任取一个属于 s 的元素，它也属于 t。先引入这个任意元素，再引入它的成员证明。"

Statement (s t : Set ℕ) : s ∩ t ⊆ t := by
  Hint "子集定义中藏着任意元素和一个成员假设。用 `intro x hx` 将两者引入上下文。"
  Hint (hidden := true) "若 hx : x ∈ s ∩ t，它包含两个成员证明。目标是 x ∈ t，因此使用 `hx.2`。"
  intro x hx
  exact hx.2

Conclusion "你证明了一条对所有成员都适用的规则。以后看见子集目标，可以先把它读作全称量词与蕴含，而不是猜测某个具体元素。"
