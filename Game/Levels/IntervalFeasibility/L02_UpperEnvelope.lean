import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 2
Title "同时满足两个上界"
Introduction "水道还有两条限制，要求位置 x 严格小于上端点 u 和 v。调度员希望用一个端点同时表达这两项要求。\n\n取两个上界的较小者。由于原要求使用严格不等号，合并时不能把它们改成非严格不等式。"

Statement (x u v : ℝ) : (x<u ∧ x<v) ↔ x<min u v := by
  Hint "找出关于 `x < min u v` 的双向刻画，并比较目标方向。"
  Hint (hidden := true) "`exact lt_min_iff.symm`。"
  exact lt_min_iff.symm

Conclusion "最小上界保留了两个严格条件。与上一关结合，就能将同一实变量的多条上下界压缩成区间。"

/-- 小于最小值等价于分别严格小于两个输入。 -/
TheoremDoc lt_min_iff as "lt_min_iff" in "区间约束与可行解"
NewTheorem lt_min_iff
