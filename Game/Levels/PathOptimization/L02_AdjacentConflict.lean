import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 2
Title "相邻的两个位置不能全选"
Introduction "证明在只有权重三和四的一段路径中，选择三和四的方案不合法。\n\n相关练习：[总能选择空方案](../pathoptimization/1)。"

Statement : ¬ Feasible [3,4] [3,4] := by
  Hint "对输入长度两项的所有可能可行性构造分情况。输入 `intro h`。"
  Hint (hidden := true) "若选第一项，下一项必须跳过；若跳过第一项，剩下的输入容不下两个选择。"
  intro h
  Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases {h}`。"
  cases h with
  | skip _ tail =>
    Hint (strict := true) "剩余输入只有一个位置。检查尾部选择的合法性时，唯一还需排除的构造是 skip。输入 `cases {tail} with | skip _ impossible => cases impossible`。"
    cases tail with | skip _ impossible => cases impossible
  | take _ _ tail =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases {tail}`。"
    cases tail

Conclusion "合法性约束作用在位置上。两个位置即使很有价值也可能不能并取。"

/-- 选择首项、跳过邻项并接上合法尾方案。 -/
TheoremDoc OdysseyPath.Feasible.take as "OdysseyPath.Feasible.take" in "路径与策略"
NewTheorem OdysseyPath.Feasible.take
