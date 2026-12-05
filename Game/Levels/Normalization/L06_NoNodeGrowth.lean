import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 6
Title "规范化不会增大树"
Introduction "除了语义正确，档案室还关心编译后公式是否会膨胀。工程师用 `.nodes` 统计树节点数。\n\n原子仍是单个文字，否定节点只翻转极性，二元节点则递归处理两个子树。对输入结构归纳，分别验证这些情况。"

Statement (p : Formula) (sign : Bool) : (p.normalize sign).nodes ≤ p.nodes := by
  Hint "归纳时仍泛化 sign。否定分支调用翻转极性的归纳假设，再用原树多出的一个节点建立界。"
  Hint (hidden := true) "二元分支展开节点计数，分别应用两个子树的不等式，并用 `Nat.add_le_add` 合并。"
  induction p generalizing sign with
  | atom i => cases sign <;> rfl
  | neg p ih => exact Nat.le_trans (ih (!sign)) (Nat.le_succ _)
  | both p q ih jh => cases sign <;> simp [Formula.normalize,Formula.nodes,Normal.nodes] <;> exact Nat.add_le_add (ih _) (jh _)
  | either p q ih jh => cases sign <;> simp [Formula.normalize,Formula.nodes,Normal.nodes] <;> exact Nat.add_le_add (ih _) (jh _)

Conclusion "范式节点数不会超过输入节点数。这是针对树大小的保证，并不是对编译器运行时间或内存占用的完整复杂度证明。"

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
