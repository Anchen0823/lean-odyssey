import Game.Metadata

World "Natural"
Level 3
Title "换一侧的零"
Introduction "把目标拆成零与后继两种情况，使用归纳假设。"

Statement (n : Nat) : 0 + n = n := by
  Hint "尝试 induction n with；后继分支把两边写成 succ 的形式。"
  Hint (hidden := true) "在后继分支可将 congrArg Nat.succ 用于归纳假设。"
  induction n with
  | zero => rfl
  | succ k ih =>
    exact congrArg Nat.succ ih

Conclusion "归纳假设描述较小输入，而不是正在证明的后继情形。"

/-- 对自然数使用 induction n with；分别证明 zero 与 succ 分支。 -/
TacticDoc induction
/-- 将同一函数作用于等式的两侧。 -/
TheoremDoc congrArg as "congrArg" in "逻辑与等式"
NewTheorem congrArg
NewTactic induction
