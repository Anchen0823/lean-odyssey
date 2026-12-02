import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 2
Title "递归调用严格下降"
Introduction "证明执行扣除分支时，新输入严格小于原输入。"

Statement (n d : ℕ) (hd : 0<d) (step : d≤n) : n-d<n := by
  Hint "用两个条件推出输入为正。"
  Hint (hidden := true) "正数减去正除数会严格减小。"
  omega

Conclusion "这个下降量解释了递归能在有限步内终止。"

/-- 从正数中减去一个正数会严格减小。 -/
TheoremDoc Nat.sub_lt as "Nat.sub_lt" in "强归纳与商余算法"
NewTheorem Nat.sub_lt
