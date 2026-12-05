import Game.Metadata

World "Invariants"
Level 5
Title "每两步回到原值"
Introduction "计数器改成每两天回到原值。奇数天的读数可能与初始值不同，但档案员只想核验第 0、2、4 等偶数天的读数。\n\n对 n 而不是 2 * n 做归纳。每增加一个 n，实际取样位置就往后移动两格，正好对应 step 的周期。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 2) = u k) (n : Nat) : u (2 * n) = u 0 := by
  Hint "归纳变量是 n。后继分支中新下标 2 * (k + 1) 与旧下标 2 * k 相差多少？"
  Hint (hidden := true) "`step (2 * k)` 给出跨越两步的等式，再用 `Eq.trans` 接上 ih。"
  induction n with
  | zero => rfl
  | succ k ih => exact Eq.trans (step (2 * k)) ih

Conclusion "周期为二的序列在偶数位置上保持初值。选择合适的取样方式，可以让多步递推与普通的一步归纳相配合。"
