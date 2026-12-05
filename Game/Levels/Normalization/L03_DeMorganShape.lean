import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 3
Title "读出嵌套德摩根变换的树形"
Introduction "把 p 或者 (q 并且 r) 的整体否定编入范式，写出每个分支的联结词和极性。\n\n相关练习：[两次翻转标记](../normalization/2)。"

Statement (p q r : Formula) : (Formula.either p (.both q r)).normalize true = Normal.both (p.normalize true) (.either (q.normalize true) (r.normalize true)) := by
  Hint "最外层析取在负极性下变为合取。输入 `rfl`。"
  Hint (hidden := true) "分别追踪 p 与内部合取的标记。"
  rfl

Conclusion "输出语法不仅控制真假，也记录哪些联结词留在了树上。"
