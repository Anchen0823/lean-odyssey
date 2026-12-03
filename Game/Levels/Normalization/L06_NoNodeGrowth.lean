import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 6
Title "规范化不会增大树"
Introduction "以节点个数度量输入公式与输出范式，证明无论标记取何值，输出节点数都不会增加。\n\n相关练习：[对两种标记同时证明语义保持](../normalization/5)。"

Statement (p : Formula) (sign : Bool) : (p.normalize sign).nodes ≤ p.nodes := by
  Hint "输入否定节点不需要在输出中新建一个节点。输入 `induction p generalizing sign`。"
  Hint (hidden := true) "二元分支分别应用两个子树的大小界，再加上根节点。"
  induction p generalizing sign with
  | atom i =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases sign <;> rfl`。"
    cases sign <;> rfl
  | neg p ih =>
    Hint (strict := true) "这一步可用 `Nat.le_trans`。将两段自然数的上界连起来。"
    Hint (strict := true) (hidden := true) "输入 `exact Nat.le_trans ({ih} (!sign)) (Nat.le_succ _)`。"
    exact Nat.le_trans (ih (!sign)) (Nat.le_succ _)
  | both p q ih jh =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。"
    Hint (strict := true) (hidden := true) "输入 `cases sign <;> simp [Formula.normalize,Formula.nodes,Normal.nodes] <;> exact Nat.add_le_add ({ih} _) ({jh} _)`。"
    cases sign <;> simp [Formula.normalize,Formula.nodes,Normal.nodes] <;> exact Nat.add_le_add (ih _) (jh _)
  | either p q ih jh =>
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。"
    Hint (strict := true) (hidden := true) "输入 `cases sign <;> simp [Formula.normalize,Formula.nodes,Normal.nodes] <;> exact Nat.add_le_add ({ih} _) ({jh} _)`。"
    cases sign <;> simp [Formula.normalize,Formula.nodes,Normal.nodes] <;> exact Nat.add_le_add (ih _) (jh _)

Conclusion "这里的保证针对树节点数，可在任何输入上使用。"

/-- 输入公式的树节点总数。 -/
DefinitionDoc OdysseyLogic.Formula.nodes as "OdysseyLogic.Formula.nodes" in "算法与编码"

/-- 范式语法树的节点数。 -/
DefinitionDoc OdysseyLogic.Normal.nodes as "OdysseyLogic.Normal.nodes" in "算法与编码"
NewDefinition OdysseyLogic.Formula.nodes OdysseyLogic.Normal.nodes

/-- 自然数加法保留两个分支的上界。 -/
TheoremDoc Nat.add_le_add as "Nat.add_le_add" in "程序与部分函数"

/-- 自然数不大于其后继。 -/
TheoremDoc Nat.le_succ as "Nat.le_succ" in "程序与部分函数"
NewTheorem Nat.add_le_add Nat.le_succ
