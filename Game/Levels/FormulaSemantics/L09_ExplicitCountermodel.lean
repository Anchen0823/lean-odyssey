import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 9
Title "挑战：为无效推理构造赋值"
Introduction "一位抄写员宣称，零号或一号原子为真，就足以推出零号原子为真。档案员需要独立检查这条语义蕴涵。\n\n这是反例挑战。题面要求否定 `Entails`，也就是说明不存在一份适用于所有赋值的这类保真证书。"

Statement : ¬ Entails (.either (.atom 0) (.atom 1)) (.atom 0) := by
  intro consequence
  have no := consequence (fun i => decide (i=1)) (by decide)
  contradiction

Conclusion "令零号原子为假、一号为真，析取前提就成立而结论不成立。一个具体反模型足以否定全称语义蕴涵。"

/-- 把可判定的命题作为布尔值计算。 -/
DefinitionDoc Decidable.decide as "Decidable.decide" in "逻辑与等式"
NewDefinition Decidable.decide

/-- 从上下文中找出互相矛盾的证据并结束证明。 -/
TacticDoc contradiction
NewTactic contradiction
