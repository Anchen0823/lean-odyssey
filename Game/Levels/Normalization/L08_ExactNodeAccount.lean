import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 8
Title "挑战：精确说明哪些节点被消去"
Introduction "证明输出节点数加上原树中的否定节点数，恰好等于输入节点数，对两种标记均成立。\n\n两种标记都要满足同一个精确计数式，留意否定节点统计自哪棵树。 需要回看相关练习时，可打开[迁移一个满足赋值](../normalization/7)。"

Statement (p : Formula) (sign : Bool) : (p.normalize sign).nodes+p.negations=p.nodes := by
  induction p generalizing sign with
  | atom i => cases sign <;> rfl
  | neg p ih => have h := ih (!sign); simp only [Formula.normalize,Formula.nodes,Formula.negations]; omega
  | both p q ih jh =>
    have a := ih false
    have b := jh false
    have c := ih true
    have d := jh true
    cases sign <;> simp only [Formula.normalize,Formula.nodes,Formula.negations,Normal.nodes] <;> omega
  | either p q ih jh =>
    have a := ih false
    have b := jh false
    have c := ih true
    have d := jh true
    cases sign <;> simp only [Formula.normalize,Formula.nodes,Formula.negations,Normal.nodes] <;> omega

Conclusion "每个输入否定恰好消去一个节点，两个子树不会被重复复制。"

/-- 输入树中否定节点的总数。 -/
DefinitionDoc OdysseyLogic.Formula.negations as "OdysseyLogic.Formula.negations" in "算法与编码"
NewDefinition OdysseyLogic.Formula.negations
