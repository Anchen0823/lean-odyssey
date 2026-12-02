import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 6
Title "组合两份蕴涵证书"
Introduction "从 p 蕴涵 q 与 q 蕴涵 r 的证书组合出 p 蕴涵 r。"

Statement (p q r : Formula) (first : Entails p q) (next : Entails q r) : Entails p r := by
  Hint "两份证书要作用在同一份赋值上。"
  Hint (hidden := true) "先由 p 的真值得到 q 的真值，再交给第二份证书。"
  intro v hp
  exact next v (first v hp)

Conclusion "语义推理可以沿多次保真变换继续传递。"
