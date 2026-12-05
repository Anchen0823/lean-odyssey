import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 8
Title "把两种性质配对"
Introduction "网络验收到了最后一步。管理员手中已有两份证书：一份保证不会混淆输入，另一份保证每个目的地都可到达。\n\n`Function.Bijective f` 表示 f 同时是单射和满射。在这关不需要重新证明两条性质，只要把已有证据组合起来。"

Statement (f : Nat → Nat) (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Function.Bijective f := by
  Hint "按定义展开双射目标。它同时需要哪两份证明？"
  Hint (hidden := true) "用 `exact ⟨hinj, hsurj⟩` 将两份证明组合起来。"
  exact ⟨hinj, hsurj⟩

Conclusion "转运网络通过双射验收。证明双射可以分别证明单射和满射；接下来研究集合的像、原像与逆映射时，这种拆解方法会反复使用。"

/-- 双射同时具有单射性与满射性。 -/
DefinitionDoc Function.Bijective as "Bijective" in "函数与等价"
NewDefinition Function.Bijective
