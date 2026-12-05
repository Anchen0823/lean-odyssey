import Game.Levels.Normalization.L05_SignedCorrectness
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 9
Title "挑战：把蕴涵化为不可满足性"
Introduction "档案室准备使用规范化程序检查一整条逻辑蕴涵。系统接受前提 p 与结论 q，生成 p 的正范式和 q 的负范式的合取。\n\n这是独立综合挑战。请证明原蕴涵有效当且仅当生成的范式在所有赋值下都为假。"

Statement (p q : Formula) : Entails p q ↔ ∀ v, (Normal.both (p.normalize false) (q.normalize true)).eval v=false := by
  constructor
  · intro implication v
    cases hp : p.eval v with
    | false => simp [Normal.eval,OdysseyNorm.correct,hp]
    | true => simp [Normal.eval,OdysseyNorm.correct,hp,implication v hp]
  · intro rejects v hp
    have h := rejects v
    simpa [Normal.eval,OdysseyNorm.correct,hp] using h

Conclusion "一个使前提为真、结论为假的赋值正是蕴涵的反模型。规范化的语义保持让它与输出公式的满足性精确对应，从而建立检验程序的逻辑规格。"
