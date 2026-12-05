import Game.Metadata

World "Invariants"
Level 3
Title "同样的初值与更新"
Introduction "修理师用相同的更新函数 F 驱动两台计数器，并设置相同的初始值。以后即使 F 的具体计算方式未知，两台装置是否始终同步？\n\n在每个归纳步骤中，归纳假设说明当前读数相同。应用同一个 F 后，两边仍然相同。"

Statement (F u v : Nat → Nat) (h0 : u 0 = v 0) (hu : ∀ k, u (k + 1) = F (u k)) (hv : ∀ k, v (k + 1) = F (v k)) (n : Nat) : u n = v n := by
  Hint "零分支用 h0。后继分支将 u (k + 1) 改写为 F (u k)，再将归纳假设送入 F。"
  Hint (hidden := true) "用 `hu k`、`congrArg F ih`、`Eq.symm (hv k)` 串成从 u (k + 1) 到 v (k + 1) 的等式链。"
  induction n with
  | zero => exact h0
  | succ k ih => exact Eq.trans (hu k) (Eq.trans (congrArg F ih) (Eq.symm (hv k)))

Conclusion "初值与确定的更新规则唯一决定整个轨道。证明中并不需要知道 F 如何计算，只需要它对相同输入给出相同输出。"
