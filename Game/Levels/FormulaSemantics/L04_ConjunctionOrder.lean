import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 4
Title "合取顺序与真值无关"
Introduction "给任意两个公式和任意赋值，证明交换合取的两个分支保持求值结果。\n\n相关练习：[从混合联结词恢复子证据](../formulasemantics/3)。"

Statement (p q : Formula) (v : ℕ → Bool) : (Formula.both p q).eval v=(Formula.both q p).eval v := by
  Hint "这道题要求对所有赋值成立。输入 `exact Bool.and_comm _ _`。"
  Hint (hidden := true) "展开两个求值后，使用布尔合取的交换律。"
  exact Bool.and_comm _ _

Conclusion "语法树可以不同而在任意赋值下具有相同的语义。"

/-- 交换布尔合取的两边保持结果。 -/
TheoremDoc Bool.and_comm as "Bool.and_comm" in "逻辑与等式"
NewTheorem Bool.and_comm
