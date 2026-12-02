import Game.Metadata

World "Invariants"
Level 8
Title "两个计数器的守恒量"
Introduction "一个计数器每步加一，另一个每步减一。找出跨越所有时刻的守恒等式。"

Statement (a b : Nat → Int) (ha : ∀ k, a (k + 1) = a k + 1) (hb : ∀ k, b (k + 1) = b k - 1) (n : Nat) : a n + b n = a 0 + b 0 := by
  Hint "逐个计数器都在变化；归纳假设应比较它们的和。"
  Hint (hidden := true) "先用 ha k 与 hb k 改写两项，再用整数算术和 ih。"
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ha k, hb k]
    omega

Conclusion "两个相反的变化抵消，守恒的是总和。"
