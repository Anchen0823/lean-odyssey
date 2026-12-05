import Game.Metadata

World "Natural"
Level 5
Title "加法如何分组"
Introduction "对最右侧的 c 归纳，证明加法结合律。\n\n相关练习：[两步之后](../natural/4)。"

Statement (a b c : Nat) : (a + b) + c = a + (b + c) := by
  Hint "先固定 a 和 b。后继分支可以把较小等式映射到 Nat.succ。输入 `induction c`。"
  Hint (hidden := true) "当 c = succ k 时，等式两边都是较小表达式再取一次后继。"
  induction c with
  | zero =>
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  | succ k ih =>
    Hint (strict := true) "这一步可用 `congrArg`。将同一函数作用于等式的两侧。输入 `exact congrArg Nat.succ {ih}`。"
    exact congrArg Nat.succ ih

Conclusion "选择递归参数作归纳变量，两侧会沿相同的方向展开。"
