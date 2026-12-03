import Game.Levels.PathOptimization.L04_SkippingBound
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 5
Title "任一可行方案都不会更好"
Introduction "给定合法选择记录，证明其权重之和不超过规格给出的值。"

Statement (xs chosen : List ℕ) (legal : Feasible xs chosen) : chosen.sum ≤ optimum xs := by
  Hint "这次按可行性的证据归纳，正好对应最后使用的构造子。"
  Hint (hidden := true) "take 分支跳过邻居，再对尾部收益使用归纳假设。"
  induction legal with
  | empty => decide
  | skip x rest ih => exact le_trans ih (OdysseyDP.skipBound x _)
  | last x => simp [optimum]
  | take x y rest ih => exact le_trans (Nat.add_le_add_left ih x) (le_max_right _ _)

Conclusion "规格成为所有合法选择的共同上界。"

/-- 任何合法选择的得分都不超过规格函数。 -/
theorem OdysseyDP.upper (xs chosen : List ℕ) (legal : Feasible xs chosen) : chosen.sum ≤ optimum xs :=
  MyGame.PathOptimization.level5 xs chosen legal

/-- 任何合法选择的得分都不超过规格函数。 -/
TheoremDoc OdysseyDP.upper as "OdysseyDP.upper" in "路径与策略"

/-- 同时在左侧加相同的自然数，保持不等式。 -/
TheoremDoc Nat.add_le_add_left as "Nat.add_le_add_left" in "路径与策略"
NewTheorem OdysseyDP.upper Nat.add_le_add_left
