import Game.Metadata

World "Natural"
Level 5
Title "加法如何分组"
Introduction "驿站的三段路线长度分别是 a、b、c。记录员有两种分组记账方式，需要确认合计不变。\n\n要证明加法结合律，先确定哪一个变量控制两边的递归。固定 a、b，对 c 归纳。"

Statement (a b c : Nat) : (a + b) + c = a + (b + c) := by
  Hint "加法对右侧参数递归。目标中的 c 是合适的归纳变量。"
  Hint (hidden := true) "和第 3 关一样，零分支用 `rfl`，后继分支将归纳假设作用到 `Nat.succ` 上。"
  induction c with
  | zero => rfl
  | succ k ih =>
    exact congrArg Nat.succ ih

Conclusion "路线如何分组都不会改变总长度。选择正确的归纳变量，能让两边的递归式与归纳假设自然对接。"
