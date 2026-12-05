import Game.Metadata

World "Natural"
Level 3
Title "换一侧的零"
Introduction "上一关是 n + 0，这次是 0 + n。加法要看第二个数才能开始算，而 n 可能是任何自然数。\n\n输入 `induction n` 会得到两个小目标。先检查零；再假设结论对某个 k 成立，证明对 k 的下一个数也成立。每次只输入一行，第一支完成后，第二支的提示会出现在左边。\n\n相关练习：[零次迭代](../natural/2)。"

Statement (n : Nat) : 0 + n = n := by
  Hint "要证明每个 n 都满足这个等式。输入 `induction n`，先看 n = 0 的目标，然后证明从一个数到下一个数的那一步。"
  induction n with
  | zero =>
    Hint "现在只要证明 0 + 0 = 0。上一关里，加零按定义就能算出来。输入 `rfl`。"
    Hint (hidden := true) "完成这个目标后，Lean 会显示第二个目标和一条新的假设。"
    rfl
  | succ k ih =>
    Hint "左边的 `{ih} : 0 + {k} = {k}` 是对上一个数的归纳假设。要前进一步，把这个等式的两边各加一。写法是 `congrArg Nat.succ {ih}`，其中 Nat.succ 的意思是加一。输入 `exact congrArg Nat.succ {ih}`。"
    Hint (hidden := true) "它得到的等式左端是 (0 + {k}) + 1，正是目标左端按定义计算一步的结果。"
    exact congrArg Nat.succ ih

Conclusion "归纳假设描述较小输入，而不是正在证明的后继情形。"

/-- 对自然数使用 induction n with；分别证明 zero 与 succ 分支。 -/
TacticDoc induction
/-- 将同一函数作用于等式的两侧。 -/
TheoremDoc congrArg as "congrArg" in "逻辑与等式"
NewTheorem congrArg
NewTactic induction
