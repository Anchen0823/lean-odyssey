import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 4
Title "合取顺序与真值无关"
Introduction "两位抄写员将同一条合取条例的两个分支写成不同顺序。档案员关心的是，无论赋值表怎样填写，求值是否一致。\n\n语法树本身不必相等；本关只要求对任意赋值的真值相等。"

Statement (p q : Formula) (v : ℕ → Bool) : (Formula.both p q).eval v=(Formula.both q p).eval v := by
  Hint "展开求值后，左右两侧是同两个布尔值的合取。"
  Hint (hidden := true) "`exact Bool.and_comm _ _`。"
  exact Bool.and_comm _ _

Conclusion "不同语法可以具有相同语义。区分语法相等与语义等价，是后续公式编译正确性的基础。"

/-- 交换布尔合取的两边保持结果。 -/
TheoremDoc Bool.and_comm as "Bool.and_comm" in "逻辑与等式"
NewTheorem Bool.and_comm
