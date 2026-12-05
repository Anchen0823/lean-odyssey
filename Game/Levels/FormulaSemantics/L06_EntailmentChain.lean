import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 6
Title "组合两份蕴涵证书"
Introduction "从 p 蕴涵 q 与 q 蕴涵 r 的证书组合出 p 蕴涵 r。\n\n相关练习：[从合取消去一条约束](../formulasemantics/5)。"

Statement (p q r : Formula) (first : Entails p q) (next : Entails q r) : Entails p r := by
  Hint "两份证书要作用在同一份赋值上。输入 `intro v hp`。"
  Hint (hidden := true) "先由 p 的真值得到 q 的真值，再交给第二份证书。"
  intro v hp
  Hint (strict := true) "从 `next` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
  Hint (strict := true) (hidden := true) "输入 `exact next {v} (first {v} {hp})`。"
  exact next v (first v hp)

Conclusion "语义推理可以沿多次保真变换继续传递。"
