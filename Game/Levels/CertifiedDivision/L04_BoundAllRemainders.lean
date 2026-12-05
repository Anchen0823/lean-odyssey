import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 4
Title "所有停机余量都合格"
Introduction "对除法算法作强归纳，证明递归输出的第二个数始终严格小于除数。\n\n目标展开成含有 if 的表达式后，输入 `split` 分别检查条件成立与条件不成立的分支。两个分支都会增加相应的假设。\n\n相关练习：[把较小输入的证书提升一步](../certifieddivision/3)。"

Statement (d : ℕ) (hd : 0<d) (n : ℕ) : (divide d hd n).2<d := by
  Hint "先区分是否已经可以停机。输入 `induction n using Nat.strong_induction_on`。"
  Hint (hidden := true) "递归分支返回子问题的同一余数。"
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [divide]`。"
    rw [divide]
    Hint (strict := true) "分别检查当前条件表达式的各个分支。"
    Hint (strict := true) (hidden := true) "输入 `split`。"
    split
    ·
      Hint (strict := true) "在左栏里找一份类型与目标相同的证明。"
      Hint (strict := true) (hidden := true) "输入 `assumption`。"
      assumption
    ·
      Hint (strict := true) "从 `{ih}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
      Hint (strict := true) (hidden := true) "输入 `exact {ih} ({n}-d) (by omega)`。"
      exact ih (n-d) (by omega)

Conclusion "余数上界独立于执行步数。"

/-- 递归算法的余数始终严格小于正除数。 -/
theorem OdysseyDiv.bound (d : ℕ) (hd : 0<d) (n : ℕ) : (divide d hd n).2<d :=
  MyGame.CertifiedDivision.level4 d hd n

/-- 递归算法的余数始终严格小于正除数。 -/
TheoremDoc OdysseyDiv.bound as "OdysseyDiv.bound" in "商余与归纳"

/-- 证明一个自然数的性质时，可使用对所有更小自然数的归纳结论。 -/
TheoremDoc Nat.strong_induction_on as "Nat.strong_induction_on" in "商余与归纳"
NewTheorem OdysseyDiv.bound Nat.strong_induction_on

/-- 依照当前匹配或条件表达式的不同分支拆开目标。 -/
TacticDoc split
NewTactic split
