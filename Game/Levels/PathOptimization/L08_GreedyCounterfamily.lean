import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 8
Title "挑战：一族始终误导贪心的输入"
Introduction "构造由 x、x+1、x 组成的路径。当 x 至少为二时，证明最优值为 2x，且选择唯一最大的中间位置严格较差。"

Statement (x : ℕ) (h : 2 ≤ x) : optimum [x,x+1,x]=2*x ∧ x+1 < optimum [x,x+1,x] := by
  have middle : x ≤ x+1 := by omega
  have ends : x+1 ≤ x+x := by omega
  simp [optimum,max_eq_right middle,max_eq_right ends]
  omega

Conclusion "这是对每个 x 都成立的一族反例，而单个数值样例只反驳一次贪心选择。"
