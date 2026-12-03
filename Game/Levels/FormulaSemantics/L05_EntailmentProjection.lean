import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 5
Title "从合取消去一条约束"
Introduction "证明对所有赋值，若 p 与 q 的合取为真，则 p 为真。\n\n相关练习：[合取顺序与真值无关](../formulasemantics/4)。"

Statement (p q : Formula) : Entails (.both p q) p := by
  Hint "蕴涵对所有赋值量化。输入 `intro v h`。"
  Hint (hidden := true) "一个布尔合取为真时，两边都为真。"
  intro v h
  Hint (strict := true) "这条等价式从左往右使用。.mp 后面的证据要与等价式的左边匹配。输入 `exact (Bool.and_eq_true_iff.mp {h}).1`。"
  exact (Bool.and_eq_true_iff.mp h).1

Conclusion "语义蕴涵是在所有赋值上保留真值。"

/-- 在所有使前提为真的赋值上结论也为真。 -/
DefinitionDoc OdysseyLogic.Entails as "OdysseyLogic.Entails" in "逻辑与等式"

/-- 布尔合取为真当且仅当两项都为真。 -/
TheoremDoc Bool.and_eq_true_iff as "Bool.and_eq_true_iff" in "逻辑与等式"
NewDefinition OdysseyLogic.Entails
NewTheorem Bool.and_eq_true_iff
