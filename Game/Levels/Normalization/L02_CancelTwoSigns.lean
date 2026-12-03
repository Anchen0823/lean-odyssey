import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 2
Title "两次翻转标记"
Introduction "输入公式外层嵌套两次否定。证明无论初始标记为何，得到的规范树都和原公式的规范树一样。\n\n相关练习：[给原子附加否定标记](../normalization/1)。"

Statement (p : Formula) (sign : Bool) : (Formula.neg (.neg p)).normalize sign=p.normalize sign := by
  Hint "每个否定节点翻转一次上层标记。输入 `cases sign <;> rfl`。"
  Hint (hidden := true) "判断标记为真和为假两个分支即可。"
  cases sign <;> rfl

Conclusion "连续两次否定不会在输出树中制造任何节点。"
