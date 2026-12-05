import Game.Metadata
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 8
Title "挑战：精确说明哪些节点被消去"
Introduction "工程师希望进一步解释编译前后究竟少了多少节点，而不只给出一个上界。\n\n`.negations` 统计原公式中的否定节点。这是独立挑战，请证明在任意初始极性下，输出节点数与被消去的否定节点数之和恰好等于输入节点数。"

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

Conclusion "每个否定节点被极性标记吸收，二元节点的两个子树则各自处理一次。因此精确的节点账目能够通过结构归纳建立。"

/-- 输入树中否定节点的总数。 -/
DefinitionDoc OdysseyLogic.Formula.negations as "OdysseyLogic.Formula.negations" in "程序正确性"
NewDefinition OdysseyLogic.Formula.negations
