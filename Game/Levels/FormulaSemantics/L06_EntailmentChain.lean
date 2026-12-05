import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "FormulaSemantics"
Level 6
Title "组合两份蕴涵证书"
Introduction "两份已经核验的航行条例分别保证 p 蕴涵 q、q 蕴涵 r。调度员希望将它们合并成从 p 到 r 的规则。\n\n对同一份任意赋值依次使用两份语义证书，不需要重新枚举全部赋值。"

Statement (p q r : Formula) (first : Entails p q) (next : Entails q r) : Entails p r := by
  Hint "引入任意赋值 v 和 p 为真的证据 hp。先使用 first，再使用 next。"
  Hint (hidden := true) "`exact next v (first v hp)`。"
  intro v hp
  exact next v (first v hp)

Conclusion "语义蕴涵具有传递性。中间真值证据把两份对所有赋值有效的规则连接起来。"
