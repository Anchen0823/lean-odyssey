import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 6
Title "先拉回再送出"
Introduction "档案员先将终点区域 t 拉回所有可能的起点，再把这些起点送回终点。这样生成的新终点清单会不会出现 t 之外的元素？\n\n这关只要求证明包含，不要求相等，也没有假设 f 是满射。对一个像集成员展开它的来源，检查原像条件。"

Statement (f : Nat → Int) (t : Set Int) : f '' (f ⁻¹' t) ⊆ t := by
  Hint "引入 y 和它的像集成员证明。从中取出的输入 x 属于 f ⁻¹' t，这意味着什么？"
  Hint (hidden := true) "可用 `rcases hy with ⟨x, hx, rfl⟩`。`rfl` 模式将 y 替换为 f x，剩下的目标正由 hx 提供。"
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hx

Conclusion "往返后得到的每个终点都属于原来的 t。不过 t 中没有任何输入来源的元素可能丢失，所以一般不能直接推出相等。"
