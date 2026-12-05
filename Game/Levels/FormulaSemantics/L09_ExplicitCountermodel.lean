import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 9
Title "挑战：为无效推理构造赋值"
Introduction "否定“零号或一号原子为真便可推出零号原子为真”，给出击穿推理的具体赋值。\n\n`contradiction` 会在当前假设中寻找互相矛盾的证据。例如同时有 `h : R` 和 `hn : ¬R`，它就可以结束当前分支。\n\n给出的赋值应使推理的前提成立、结论失败，两项都要可检查。 需要回看相关练习时，可打开[矛盾前提的模型](../formulasemantics/7)。"

Statement : ¬ Entails (.either (.atom 0) (.atom 1)) (.atom 0) := by
  intro consequence
  have no := consequence (fun i => decide (i=1)) (by decide)
  contradiction

Conclusion "一个取零号为假、一号为真的赋值就能推翻全称蕴涵。"

/-- 把可判定的命题作为布尔值计算。 -/
DefinitionDoc Decidable.decide as "Decidable.decide" in "逻辑与等式"
NewDefinition Decidable.decide

/-- 从上下文中找出互相矛盾的证据并结束证明。 -/
TacticDoc contradiction
NewTactic contradiction
