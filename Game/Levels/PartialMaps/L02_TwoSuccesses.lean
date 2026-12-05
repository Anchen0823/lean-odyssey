import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 2
Title "传递两个成功证据"
Introduction "这次转运记录完整：第一站将 x 转成 y，第二站将 y 转成 z，两次调用都成功。\n\n将第一阶段的成功等式代入 `bind`，其定义便会将 y 交给 g。剩余目标应当由第二份成功记录提供。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (y : β) (z : γ) (h : f x=some y) (k : g y=some z) : (f x).bind g=some z := by
  Hint "使用 `rw [h]`，观察 `some y` 进入 bind 后的目标。"
  Hint (hidden := true) "`exact k`。"
  rw [h]
  exact k

Conclusion "两条成功等式组成了一次完整的运行轨迹。即使不知道两个阶段的内部实现，也能通过接口证据确定这次复合调用的结果。"
