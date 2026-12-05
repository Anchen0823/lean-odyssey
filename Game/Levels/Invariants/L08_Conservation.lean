import Game.Metadata

World "Invariants"
Level 8
Title "两个计数器的守恒量"
Introduction "一个计数器每步加一，另一个每步减一。找出跨越所有时刻的守恒等式。\n\n相关练习：[估计线性增长的上界](../invariants/7)、[固定和时的下界](../algebra/4)。"

Statement (a b : Nat → Int) (ha : ∀ k, a (k + 1) = a k + 1) (hb : ∀ k, b (k + 1) = b k - 1) (n : Nat) : a n + b n = a 0 + b 0 := by
  Hint "逐个计数器都在变化；归纳假设应比较它们的和。输入 `induction n`。"
  Hint (hidden := true) "先用 ha k 与 hb k 改写两项，再用整数算术和 ih。"
  induction n with
  | zero =>
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  | succ k ih =>
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [ha {k}, hb {k}]`。"
    rw [ha k, hb k]
    Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
    omega

Conclusion "两个相反的变化抵消，守恒的是总和。"
