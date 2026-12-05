import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 4
Title "给像集成员一个来源"
Introduction "构造一个输入作见证，并说明函数会把它送到目标元素。\n\n相关练习：[复合的原像](../setmaps/3)。"

Statement (f : Nat → Int) (s : Set Nat) (x : Nat) (hx : x ∈ s) : f x ∈ f '' s := by
  Hint "像集成员需要一个属于 s 的输入和一个输出等式。输入 `exact ⟨x, hx, rfl⟩`。"
  Hint (hidden := true) "依次给出 x、hx 和等式 f x = f x。"
  exact ⟨x, hx, rfl⟩

Conclusion "提供这样一个来源就能证明某值属于像集。"
