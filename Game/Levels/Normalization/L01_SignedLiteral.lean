import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 1
Title "给原子附加否定标记"
Introduction "证明从原子产生的负文字在任何赋值下都读出原子真值的反面。\n\n相关练习：[矛盾前提的模型](../formulasemantics/7)、[两个计数器的守恒量](../invariants/8)。"

Statement (i : ℕ) (v : ℕ → Bool) : ((Formula.atom i).normalize true).eval v = !(v i) := by
  Hint "范式只在文字上保存否定标记。输入 `rfl`。"
  Hint (hidden := true) "展开原子分支后，读取标记为真的文字。"
  rfl

Conclusion "范式类型已经排除了任意嵌套否定的语法。"

/-- 否定仅在文字中通过标记表示的公式树。 -/
DefinitionDoc OdysseyLogic.Normal as "OdysseyLogic.Normal" in "算法与编码"

/-- 在给定赋值下读取范式真值。 -/
DefinitionDoc OdysseyLogic.Normal.eval as "OdysseyLogic.Normal.eval" in "算法与编码"

/-- 通过极性标记把公式递归转换为否定范式。 -/
DefinitionDoc OdysseyLogic.Formula.normalize as "OdysseyLogic.Formula.normalize" in "算法与编码"
NewDefinition OdysseyLogic.Normal OdysseyLogic.Normal.eval OdysseyLogic.Formula.normalize
