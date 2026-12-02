import Game.Levels.PartialMaps.L03_RecoverIntermediate
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 6
Title "恢复成功域的充要条件"
Introduction "证明二段计算有某个成功结果当且仅当第一段有一个使第二段也能继续的成功值。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) : (∃ z, (f x).bind g=some z) ↔ ∃ y, f x=some y ∧ ∃ z, g y=some z := by
  Hint "先固定最终输出并拆开成功轨迹。"
  Hint (hidden := true) "在两个存在量词之间重新排列取得的见证。"
  constructor
  · rintro ⟨z,ok⟩
    obtain ⟨y,first,second⟩ := (OdysseyPartial.trace f g x z).mp ok
    exact ⟨y,first,z,second⟩
  · rintro ⟨y,first,z,second⟩
    exact ⟨z,(OdysseyPartial.trace f g x z).mpr ⟨y,first,second⟩⟩

Conclusion "部分函数的成功域会随下一步需要的输入进一步收缩。"
