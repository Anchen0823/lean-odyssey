import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 1
Title "给原子附加否定标记"
Introduction "档案室引入公式编译器，将含任意否定节点的公式树转换为只在原子处保存否定标记的范式 `Normal`。\n\n`normalize true` 表示在负极性下编译公式。对单个原子，输出应当是带负标记的文字，其求值就是原子真值的反面。"

Statement (i : ℕ) (v : ℕ → Bool) : ((Formula.atom i).normalize true).eval v = !(v i) := by
  Hint "查看 `Formula.normalize` 的原子分支，再查看负文字的求值。"
  Hint (hidden := true) "两边按定义相同，使用 `rfl`。"
  rfl

Conclusion "范式的类型本身就不允许任意嵌套否定。通过限定输出语法，编译器的结构要求直接反映在类型中。"

/-- 否定仅在文字中通过标记表示的公式树。 -/
DefinitionDoc OdysseyLogic.Normal as "OdysseyLogic.Normal" in "算法与编码"

/-- 在给定赋值下读取范式真值。 -/
DefinitionDoc OdysseyLogic.Normal.eval as "OdysseyLogic.Normal.eval" in "算法与编码"

/-- 通过极性标记把公式递归转换为否定范式。 -/
DefinitionDoc OdysseyLogic.Formula.normalize as "OdysseyLogic.Formula.normalize" in "算法与编码"
NewDefinition OdysseyLogic.Normal OdysseyLogic.Normal.eval OdysseyLogic.Formula.normalize
