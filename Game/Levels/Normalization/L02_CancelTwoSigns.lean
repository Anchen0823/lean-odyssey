import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 2
Title "两次翻转标记"
Introduction "编译器遇到连续两个否定节点。工程师希望核验它们是否可以在输出中完全消去。\n\n参数 sign 记录当前极性；经过否定节点时翻转一次。无论初始极性为何，翻转两次都应恢复原标记。"

Statement (p : Formula) (sign : Bool) : (Formula.neg (.neg p)).normalize sign=p.normalize sign := by
  Hint "sign 是 Bool，分别检查两个可能值。"
  Hint (hidden := true) "`cases sign <;> rfl`。"
  cases sign <;> rfl

Conclusion "两个连续否定不会在范式中留下额外节点。极性参数使编译器能够向下传递否定，而无需构造中间否定树。"
