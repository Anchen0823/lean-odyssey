import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 7
Title "满射恢复输出集合"
Introduction "调度员升级网络，保证每个整数终点都能从某个自然数起点到达。现在重新检查上一关的往返操作。\n\n已知 f 满射。要证明集合相等，正向仍用一般包含关系；反向则必须为任意 y ∈ t 找到一个真正能到达 y 的输入。"

Statement (f : Nat → Int) (hf : Function.Surjective f) (t : Set Int) : f '' (f ⁻¹' t) = t := by
  Hint "用 `ext y` 和 `constructor`。正向拆解像集见证；反向先对 y 使用满射假设。"
  Hint (hidden := true) "`rcases hf y with ⟨x, rfl⟩` 后，原来的 hy 就表示 f x ∈ t。用 x、hy 和 rfl 构造像集成员。"
  ext y
  constructor
  · intro h
    rcases h with ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    rcases hf y with ⟨x, rfl⟩
    exact ⟨x, hy, rfl⟩

Conclusion "满射补上了上一关缺少的来源，保证原像再取像能恢复任意输出集合。注意这里恢复的是输出端，不是输入端。"
