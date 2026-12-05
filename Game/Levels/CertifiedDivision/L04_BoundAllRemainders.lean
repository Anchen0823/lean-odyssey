import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 4
Title "所有停机余量都合格"
Introduction "通信站不满足于验证几个停止状态，而要求对所有输入证明，程序返回的余数始终小于正除数。\n\n由于递归不是固定地减一，而是减去 d，普通后继归纳不够直接。使用强归纳 `Nat.strong_induction_on`，让归纳假设可以应用于任意严格较小的输入。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : (divide d hd n).2<d := by
  Hint "对 n 作强归纳，在 ind 分支 `rw [divide]` 后使用 `split`。"
  Hint (hidden := true) "停止分支用已有的比较；递归分支调用 `ih (n-d) (by omega)`，用下降条件证明这个输入比 n 小。"
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [divide]
    split
    · assumption
    · exact ih (n-d) (by omega)

Conclusion "停止分支直接满足余数界，递归分支保持子程序的余数不变。因此严格余数界对任意输入都成立，而不依赖具体递归次数。"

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
