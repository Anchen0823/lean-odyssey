import Game.Metadata

World "Natural"
Level 3
Title "换一侧的零"
Introduction "林舟问：如果从起点 0 出发走任意 n 步，最终是不是就在 n？数学上显然，但 Lean 不会直接展开未知的 n。\n\n这次用归纳法。先证明 n = 0；再假设对 k 成立，证明对 `Nat.succ k` 也成立。两个分支缺一不可。"

Statement (n : Nat) : 0 + n = n := by
  Hint "右侧的 n 是未知量，无法直接按加法定义展开。可以按照 n 的构造方式做归纳。"
  Hint (hidden := true) "输入 `induction n with`，分别处理 `zero` 与 `succ k ih`。后继分支考虑 `congrArg Nat.succ ih`。"
  induction n with
  | zero => rfl
  | succ k ih =>
    exact congrArg Nat.succ ih

Conclusion "你完成了第一份归纳证明。归纳假设只保证较小的 k；将相同的函数施加到等式两边，就能得到下一步。"

/-- 对自然数使用 induction n with；分别证明 zero 与 succ 分支。 -/
TacticDoc induction
/-- 将同一函数作用于等式的两侧。 -/
TheoremDoc congrArg as "congrArg" in "逻辑与等式"
NewTheorem congrArg
NewTactic induction
