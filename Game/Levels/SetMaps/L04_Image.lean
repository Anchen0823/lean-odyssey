import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 4
Title "给像集成员一个来源"
Introduction "现在换一个问题。调度员从起始区域 s 出发，统计所有能够到达的终点。\n\n`f '' s` 是 s 在 f 下的像。要证明某个整数 y 属于像，必须找出自然数 x，证明 x 属于 s，并证明 `f x = y`。这一关的候选输入已经给出。"

Statement (f : Nat → Int) (s : Set Nat) (x : Nat) (hx : x ∈ s) : f x ∈ f '' s := by
  Hint "目标是证明 f x 有一个来自 s 的输入来源。上下文中的 x 和 hx 能否提供这两项？"
  Hint (hidden := true) "用 `exact ⟨x, hx, rfl⟩`，依次给出输入、成员资格和输出等式。"
  exact ⟨x, hx, rfl⟩

Conclusion "像集成员证明包含来源见证，而原像成员只需检查函数值。区分这两种定义，就不容易在像与原像的证明中迷路。"
