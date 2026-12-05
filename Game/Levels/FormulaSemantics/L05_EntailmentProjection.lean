import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 5
Title "从合取消去一条约束"
Introduction "档案员开始核验推理规则。课程中的 `Entails p q` 表示：对每一份赋值，只要 p 的求值为 true，q 的求值也为 true。\n\n本关的前提是合取。选取任意赋值及前提为真的证据，再从中提取左侧子公式为真。"

Statement (p q : Formula) : Entails (.both p q) p := by
  Hint "先 `intro v h`，展开语义蕴涵的全称条件。"
  Hint (hidden := true) "`Bool.and_eq_true_iff.mp h` 给出两个子公式为真的证据，取 `.1`。"
  intro v h
  exact (Bool.and_eq_true_iff.mp h).1

Conclusion "语义蕴涵是对所有赋值的保证，不是一次真值表检查。合取的投影在任何赋值下都有效。"

/-- 在所有使前提为真的赋值上结论也为真。 -/
DefinitionDoc OdysseyLogic.Entails as "OdysseyLogic.Entails" in "逻辑与等式"

/-- 布尔合取为真当且仅当两项都为真。 -/
TheoremDoc Bool.and_eq_true_iff as "Bool.and_eq_true_iff" in "逻辑与等式"
NewDefinition OdysseyLogic.Entails
NewTheorem Bool.and_eq_true_iff
