import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 4
Title "所有停机余量都合格"
Introduction "对除法算法作强归纳，证明递归输出的第二个数始终严格小于除数。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : (divide d hd n).2<d := by
  Hint "先区分是否已经可以停机。"
  Hint (hidden := true) "递归分支返回子问题的同一余数。"
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divide]
    split
    · assumption
    · exact ih (n-d) (by omega)

Conclusion "余数上界独立于执行步数。"

/-- 递归算法的余数始终严格小于正除数。 -/
theorem OdysseyDiv.bound (d : ℕ) (hd : 0<d) (n : ℕ) : (divide d hd n).2<d :=
  MyGame.CertifiedDivision.level4 d hd n

/-- 递归算法的余数始终严格小于正除数。 -/
TheoremDoc OdysseyDiv.bound as "OdysseyDiv.bound" in "商余算法"

/-- 证明一个自然数的性质时，可使用对所有更小自然数的归纳结论。 -/
TheoremDoc Nat.strong_induction_on as "Nat.strong_induction_on" in "强归纳与商余算法"
NewTheorem OdysseyDiv.bound Nat.strong_induction_on

/-- 依照当前匹配或条件表达式的不同分支拆开目标。 -/
TacticDoc split
NewTactic split
