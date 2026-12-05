import Game.Metadata
import Lean

World "Quantifiers"
Level 3
Title "一个反例足以推翻全称"
Introduction "港口的旧条例声称所有船都满足 P。调查员找到一艘不满足 P 的船，并提交了它的编号和不满足的证据。\n\n要否定全称命题，不必检查其余船只。把这个具体反例代入假设的全称规则，就能产生矛盾。"

Statement (α : Type) (P : α → Prop) : (∃ x, ¬ P x) → ¬ (∀ x, P x) := by
  Hint "先引入存在反例的假设和全称假设。目标应当是 False。"
  Hint (hidden := true) "用 `rcases` 取出反例 x 及 `hn : ¬ P x`。若全称假设名为 hall，`hall x` 与 hn 矛盾。"
  intro he hall
  rcases he with ⟨x, hn⟩
  exact hn (hall x)

Conclusion "一份反例足以否定全称声明。注意此处已有反例的存在证明；反过来从全称命题的否定构造反例，还需要考虑逻辑条件。"
