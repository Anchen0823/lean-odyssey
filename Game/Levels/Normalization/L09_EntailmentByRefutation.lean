import Game.Levels.Normalization.L05_SignedCorrectness
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 9
Title "挑战：把蕴涵化为不可满足性"
Introduction "把 p 蕴涵 q 转成一个范式公式在所有赋值下一律为假，证明该检验的两个方向。\n\n一个条件量化所有赋值，另一个检验范式的求值。检查两种说法是否能互推。 需要回看相关练习时，可打开[迁移一个满足赋值](../normalization/7)。"

Statement (p q : Formula) : Entails p q ↔ ∀ v, (Normal.both (p.normalize false) (q.normalize true)).eval v=false := by
  constructor
  · intro implication v
    cases hp : p.eval v with
    | false => simp [Normal.eval,OdysseyNorm.correct,hp]
    | true => simp [Normal.eval,OdysseyNorm.correct,hp,implication v hp]
  · intro rejects v hp
    have h := rejects v
    simpa [Normal.eval,OdysseyNorm.correct,hp] using h

Conclusion "从原始逻辑规格到范式不可满足性检验，两方向都有可复核的证明。"
