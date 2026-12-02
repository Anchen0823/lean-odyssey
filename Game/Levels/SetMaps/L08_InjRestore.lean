import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 8
Title "单射恢复输入集合"
Introduction "交换往返顺序：要恢复输入集合，找出需要单射的那一行。"

Statement (f : Nat → Int) (hf : Function.Injective f) (s : Set Nat) : f ⁻¹' (f '' s) = s := by
  Hint "见证来自 s，目标却是当前输入属于 s。两者的像相等。"
  Hint (hidden := true) "若 he : f z = f x，则 hf he : z = x；用这个等式把 hz : z ∈ s 转为 x ∈ s。"
  ext x
  constructor
  · intro h
    rcases h with ⟨z, hz, he⟩
    exact (hf he) ▸ hz
  · intro hx
    exact ⟨x, hx, rfl⟩

Conclusion "这里使用的是从输出相等返回输入相等的能力，正好由单射提供。"
