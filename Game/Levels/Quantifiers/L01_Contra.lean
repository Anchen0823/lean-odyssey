import Game.Metadata
import Lean

World "Quantifiers"
Level 1
Title "逆否推理"
Introduction "一条航行条例写着：满足出港条件 P 的船一定具有凭证 Q。现在管理员确认某艘船没有凭证 Q，能否断定它不满足出港条件？\n\n这就是逆否推理。Lean 中 `¬ Q` 是 `Q → False`，要证明 `¬ P`，可以先假设 P 成立，再利用原蕴含产生矛盾。"

Statement (P Q : Prop) (f : P → Q) : ¬ Q → ¬ P := by
  Hint "先引入 ¬Q，再为了证明 ¬P 引入 P。此时目标是 False。"
  Hint (hidden := true) "若两份假设分别命名为 hn、hp，`f hp` 提供 Q，`hn (f hp)` 就提供 False。"
  intro hn hp
  exact hn (f hp)

Conclusion "逆否推理不需要假设排中律。只要能从 P 得到 Q，就能把 ¬Q 转化成 ¬P。"
