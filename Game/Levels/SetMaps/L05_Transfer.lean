import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 5
Title "把包含关系移到另一侧"
Introduction "调度员要确认 s 中的所有货物最终都会进入 t。他可以从输出端检查 `f '' s ⊆ t`，也可以在输入端检查 `s ⊆ f ⁻¹' t`。\n\n证明这两个要求等价。一个方向要构造像集成员，另一个方向要取出像集成员携带的来源。"

Statement (f : Nat → Int) (s : Set Nat) (t : Set Int) : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  Hint "先拆开 ↔。正向任选 x ∈ s，给包含假设提供 f x 的像集成员证明；反向任选 y 属于像，取出它的来源。"
  Hint (hidden := true) "正向可构造 `⟨x, hx, rfl⟩`；反向 `rcases hy with ⟨x, hx, rfl⟩`，将 y 替换为 f x，再使用原像包含假设。"
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h hx

Conclusion "两个包含问题其实描述同一条规则：每个属于 s 的输入，其函数值都属于 t。像和原像之间的这种对应是后续许多集合证明的基础。"
