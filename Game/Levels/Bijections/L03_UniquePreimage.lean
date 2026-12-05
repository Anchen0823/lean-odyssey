import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 3
Title "从双射恢复唯一输入"
Introduction "调度员知道货物到达终点 y，但想找到它的唯一来源。等价 e 的逆函数已经提供了一个候选输入。\n\n`∃! x, ...` 表示存在唯一的 x。除了构造一个满足条件的见证，还必须证明任何其他满足条件的候选都等于该见证。"

Statement {α β : Type*} (e : α ≃ β) (y : β) : ∃! x : α, e x=y := by
  Hint "用 `e.symm y` 作见证，`e.apply_symm_apply y` 验证它的输出。用 `refine` 留下唯一性目标。"
  Hint (hidden := true) "引入任意候选 x 及 hx，将 hx 与 `e.apply_symm_apply y` 的反向等式连接，再用 `e.injective`。"
  refine ⟨e.symm y,e.apply_symm_apply y,?_⟩
  intro x hx
  exact e.injective (hx.trans (Eq.symm (e.apply_symm_apply y)))

Conclusion "逆函数保证原像存在，单射保证原像唯一。证明唯一存在时，必须完成这两个不同的证明义务。"

/-- 先取逆像再映回原输出。 -/
TheoremDoc Equiv.apply_symm_apply as "Equiv.apply_symm_apply" in "函数与等价"
NewTheorem Equiv.apply_symm_apply
