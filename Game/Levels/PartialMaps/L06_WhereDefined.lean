import Game.Levels.PartialMaps.L03_RecoverIntermediate
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 6
Title "恢复成功域的充要条件"
Introduction "调度员想找出整条流水线能够成功处理的输入。仅知道第一阶段成功还不够，因为它的输出可能恰好落在第二阶段的失败范围内。\n\n题面左侧表示存在某个最终成功结果，右侧表示存在一个第一阶段成功且能被第二阶段继续处理的中间值。利用已证明的成功轨迹等价式重新组织见证。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) : (∃ z, (f x).bind g=some z) ↔ ∃ y, f x=some y ∧ ∃ z, g y=some z := by
  Hint "正向从最终输出 z 与成功等式出发，使用 `OdysseyPartial.trace f g x z` 的 `.mp` 方向。"
  Hint (hidden := true) "反向取出中间值 y、最终值 z 及两份成功证据，用 `.mpr` 组装组合成功等式。"
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨y,first,second⟩ := (OdysseyPartial.trace f g x z).mp ok
    exact ⟨y,first,z,second⟩
  · rintro ⟨y,first,z,second⟩
    exact ⟨z,(OdysseyPartial.trace f g x z).mpr ⟨y,first,second⟩⟩

Conclusion "复合部分函数的成功域由两段共同决定。第一步的成功值必须满足下一步的输入要求，才能保证最终存在成功结果。"
