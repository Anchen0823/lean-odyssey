import Game.Levels.PathOptimization.L04_SkippingBound
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 5
Title "任一可行方案都不会更好"
Introduction "工程师现在需要验证递归规格真的能控制所有合法方案，而不是只计算了某几个候选。\n\n这次归纳的对象不是输入列表，而是合法性证据 `legal`。它的构造子恰好描述空、跳过、最后一项和选取首项后跳过邻居的四种情况。"

Statement (xs chosen : List ℕ) (legal : Feasible xs chosen) : chosen.sum ≤ optimum xs := by
  Hint "使用 `induction legal with`，让每个分支与可行性构造子对应。"
  Hint (hidden := true) "skip 分支使用 `OdysseyDP.skipBound`；take 分支先用 `Nat.add_le_add_left ih x`，再接 `le_max_right _ _`。"
  induction legal with
  | empty => decide
  | skip x rest ih => exact le_trans ih (OdysseyDP.skipBound x _)
  | last x => simp [optimum]
  | take x y rest ih => exact le_trans (Nat.add_le_add_left ih x) (le_max_right _ _)

Conclusion "任何合法记录的收益和都不超过 optimum。这是一半最优性证明：规格给出统一上界，但还需要证明这个值能被某个方案达到。"

/-- 任何合法选择的得分都不超过规格函数。 -/
theorem OdysseyDP.upper (xs chosen : List ℕ) (legal : Feasible xs chosen) : chosen.sum ≤ optimum xs :=
  MyGame.PathOptimization.level5 xs chosen legal

/-- 任何合法选择的得分都不超过规格函数。 -/
TheoremDoc OdysseyDP.upper as "OdysseyDP.upper" in "路径与策略"

/-- 同时在左侧加相同的自然数，保持不等式。 -/
TheoremDoc Nat.add_le_add_left as "Nat.add_le_add_left" in "路径与策略"
NewTheorem OdysseyDP.upper Nat.add_le_add_left
