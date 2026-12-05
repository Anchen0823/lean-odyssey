import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 1
Title "从赋值表读取原子"
Introduction "假定编号 i 的开关打开，计算表示该原子的公式在这份赋值下的真值。\n\n相关练习：[用一个可判定条件定位失败](../decisions/7)。"

Statement (v : ℕ → Bool) (i : ℕ) (on : v i=true) : (Formula.atom i).eval v=true := by
  Hint "原子不会引入任何逻辑运算。输入 `exact on`。"
  Hint (hidden := true) "展开 Formula.eval 时，原子分支直接返回 v i。"
  exact on

Conclusion "同一公式可随赋值不同而产生不同真值。"

/-- 由编号原子、否定、合取、析取递归构成的语法树。 -/
DefinitionDoc OdysseyLogic.Formula as "OdysseyLogic.Formula" in "逻辑与等式"

/-- 用一份布尔赋值解释命题公式。 -/
DefinitionDoc OdysseyLogic.Formula.eval as "OdysseyLogic.Formula.eval" in "逻辑与等式"

/-- 布尔值真，对应开关打开。 -/
DefinitionDoc Bool.true as "Bool.true" in "逻辑与等式"

/-- 布尔值假，对应开关关闭。 -/
DefinitionDoc Bool.false as "Bool.false" in "逻辑与等式"
NewDefinition OdysseyLogic.Formula OdysseyLogic.Formula.eval Bool.true Bool.false
