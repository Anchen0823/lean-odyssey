import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 7
Title "一次遍历保存的两个数"
Introduction "证明一次递归返回的第一项是完整路径的最优值，第二项是去掉首位置后的最优值。\n\n相关练习：[组装达到上界的方案](../pathoptimization/6)。"

Statement (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) := by
  Hint "处理首位置只需要尾部的最优值以及再向后移动一次的最优值。输入 `induction xs`。"
  Hint (hidden := true) "对列表归纳，让同一归纳假设同时说明这两个数。"
  induction xs with
  | nil =>
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  | cons x xs ih =>
    Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change (max (scores {xs}).1 ({x}+(scores {xs}).2),(scores {xs}).1)=_`。"
    change (max (scores xs).1 (x+(scores xs).2),(scores xs).1)=_
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{ih}]`。"
    rw [ih]
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases {xs}`。"
    cases xs with
    | nil =>
      Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [optimum]`。"
      simp [optimum]
    | cons y ys =>
      Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
      rfl

Conclusion "这说明代码每个输入位置只需要一次递归调用。"

/-- 单遍递归返回当前路径和尾路径的两个最佳值。 -/
theorem OdysseyDP.pair (xs : List ℕ) : scores xs=(optimum xs,optimum xs.tail) :=
  MyGame.PathOptimization.level7 xs

/-- 单遍递归返回当前路径和尾路径的两个最佳值。 -/
TheoremDoc OdysseyDP.pair as "OdysseyDP.pair" in "路径与策略"
NewTheorem OdysseyDP.pair

/-- 一次递归返回当前及尾路径的两项最佳得分。 -/
DefinitionDoc OdysseyPath.scores as "OdysseyPath.scores" in "算法与编码"
NewDefinition OdysseyPath.scores
