import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 2
Title "原像保交"
Introduction "调度员有两份终点限制：货物必须同时到达 s 和 t。可以先合并终点限制再寻找输入，也可以分别寻找符合两条限制的输入，再取交集。\n\n证明两种做法得到同一个输入集合。先使用外延性，再把原像和交集的成员条件读成关于 f n 的两个命题。"

Statement (f : Nat → Int) (s t : Set Int) : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by
  Hint "用 `ext n` 后，读出等价式两边分别要求 f n 满足哪些条件。"
  Hint (hidden := true) "`constructor` 后，每支引入 h，都可用 `⟨h.1, h.2⟩` 构造对侧成员证明。"
  ext n
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.1, h.2⟩

Conclusion "原像保持交集，因为两个条件都是在同一个函数值 f n 上检查的。这里不需要单射或满射假设。"
