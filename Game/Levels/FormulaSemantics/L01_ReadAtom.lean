import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 1
Title "从赋值表读取原子"
Introduction "档案室开始将航行条例写成计算机可处理的公式树。`Formula.atom i` 表示编号 i 的原子命题，赋值 `v : ℕ → Bool` 为每个编号指定真假。\n\n求值 `.eval v` 计算整棵树的布尔真值。原子没有子公式，其值直接来自赋值表。"

Statement (v : ℕ → Bool) (i : ℕ) (on : v i=true) : (Formula.atom i).eval v=true := by
  Hint "展开原子公式的求值定义，看看目标是否就是已有的 on。"
  Hint (hidden := true) "`exact on`。"
  exact on

Conclusion "原子公式的语法只记录编号，真假则由赋值决定。接下来将逐层解释逻辑联结词。"

/-- 由编号原子、否定、合取、析取递归构成的语法树。 -/
DefinitionDoc OdysseyLogic.Formula as "OdysseyLogic.Formula" in "逻辑与等式"

/-- 用一份布尔赋值解释命题公式。 -/
DefinitionDoc OdysseyLogic.Formula.eval as "OdysseyLogic.Formula.eval" in "逻辑与等式"

/-- 布尔值真，对应开关打开。 -/
DefinitionDoc Bool.true as "Bool.true" in "逻辑与等式"

/-- 布尔值假，对应开关关闭。 -/
DefinitionDoc Bool.false as "Bool.false" in "逻辑与等式"
NewDefinition OdysseyLogic.Formula OdysseyLogic.Formula.eval Bool.true Bool.false
