import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 3
Title "读出嵌套德摩根变换的树形"
Introduction "工程师用一棵较复杂的树检验编译器：对「p 或者 (q 并且 r)」整体取否定。\n\n在负极性下，析取变合取、合取变析取，负极性继续传给子树。题面不仅要求真值相同，还要求输出树恰好具有指定结构。"

Statement (p q r : Formula) : (Formula.either p (.both q r)).normalize true = Normal.both (p.normalize true) (.either (q.normalize true) (r.normalize true)) := by
  Hint "先追踪最外层析取在负极性下产生的节点，再追踪内部合取。"
  Hint (hidden := true) "按定义展开规范化即可，试用 `rfl`。"
  rfl

Conclusion "德摩根变换会改变内部联结词，但保留子公式之间的层次。这里的等式验证的是实际输出语法。"
