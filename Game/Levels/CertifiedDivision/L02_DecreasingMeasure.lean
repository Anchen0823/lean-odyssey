import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 2
Title "递归调用严格下降"
Introduction "证明执行扣除分支时，新输入严格小于原输入。\n\n相关练习：[余量小于除数时停机](../certifieddivision/1)。"

Statement (n d : ℕ) (hd : 0<d) (step : d≤n) : n-d<n := by
  Hint "用两个条件推出输入为正。输入 `omega`。"
  Hint (hidden := true) "正数减去正除数会严格减小。"
  omega

Conclusion "这个下降量解释了递归能在有限步内终止。"

/-- 从正数中减去一个正数会严格减小。 -/
TheoremDoc Nat.sub_lt as "Nat.sub_lt" in "商余与归纳"
NewTheorem Nat.sub_lt
