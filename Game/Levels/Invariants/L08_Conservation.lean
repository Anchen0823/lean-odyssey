import Game.Metadata

World "Invariants"
Level 8
Title "两个计数器的守恒量"
Introduction "补给站有两个整数计数器。每转移一份物资，a 增加 1，b 减少 1。两个读数都在变，调度员想确认它们的总和始终不变。\n\n用归纳证明守恒量 `a n + b n`。不要分别尝试证明两个计数器保持初值；真正不变的是它们的组合。"

Statement (a b : Nat → Int) (ha : ∀ k, a (k + 1) = a k + 1) (hb : ∀ k, b (k + 1) = b k - 1) (n : Nat) : a n + b n = a 0 + b 0 := by
  Hint "对 n 归纳。后继分支先将 a、b 的新读数分别按 ha、hb 改写。"
  Hint (hidden := true) "使用 `rw [ha k, hb k]`，剩余目标可以由整数线性算术和归纳假设 ih 完成，试试 `omega`。"
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ha k, hb k]
    omega

Conclusion "一增一减在总和中抵消。找不变量时，重要的不是每个变量都不变，而是找到在更新过程中始终保持的关系。"
