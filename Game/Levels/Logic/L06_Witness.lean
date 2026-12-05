import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 6
Title "搬运一个见证"
Introduction "最后一座灯塔的记录写着：至少有一盏灯已接通电源。林舟问，能否据此保证至少有一盏灯可以点亮？\n\n存在命题 `∃ x, P x` 携带一个对象以及它满足 P 的证明。取出这个对象，再用它构造新的存在证明。"

Statement (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x := by
  Hint "先引入存在假设。用 `rcases` 取出对象及它满足 P 的证明。"
  Hint (hidden := true) "若假设名为 h，试试 `rcases h with ⟨x, hx⟩`，接着 `use x`，最后利用 step 证明 Q x。"
  intro h
  rcases h with ⟨x, hx⟩
  use x
  exact step x hx

Conclusion "第一座灯塔重新亮了。你已掌握引入假设、拆分条件、处理矛盾和搬运见证的方法。离开森林后，可前往自然数王国、集合群岛或代数大陆。"

NewTactic use
