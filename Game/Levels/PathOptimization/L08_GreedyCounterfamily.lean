import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 8
Title "挑战：一族始终误导贪心的输入"
Introduction "调度员仍希望使用一种简单贪心规则：总是优先选择收益最大的单个位置。工程师提出一整族测试路径，而不只给一个反例。\n\n这是独立挑战。对任意 x≥2，证明路径 [x,x+1,x] 的最优值为 2*x，并且中间位置的收益严格小于最优值。"

Statement (x : ℕ) (h : 2 ≤ x) : optimum [x,x+1,x]=2*x ∧ x+1 < optimum [x,x+1,x] := by
  have middle : x ≤ x+1 := by omega
  have ends : x+1 ≤ x+x := by omega
  simp [optimum,max_eq_right middle,max_eq_right ends]
  omega

Conclusion "只要 x≥2，两端之和就大于中间单项。这个参数化反例表明错误不是偶然出现于某个具体输入，而是存在无限多个具有同一失败结构的输入。"
