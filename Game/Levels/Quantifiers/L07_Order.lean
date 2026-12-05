import Game.Metadata
import Lean

World "Quantifiers"
Level 7
Title "交换量词会怎样"
Introduction "最后两条泊位编号规则看上去只交换了两个量词：每艘编号 x 的船都能选出编号 x + 1 的泊位；或者预先选出一个泊位，要求它的编号对所有船都等于 x + 1。\n\n本关同时证明第一条成立、第二条不成立。先拆开合取，再判断每个分支中见证可以依赖谁。"

Statement : (∀ x : Nat, ∃ y : Nat, y = x + 1) ∧ ¬ (∃ y : Nat, ∀ x : Nat, y = x + 1) := by
  Hint "正向先任选 x，再选 y；反向先拿到统一的 y，此时可以选择一个能使等式矛盾的 x。"
  Hint (hidden := true) "第一项用 x + 1 作为见证。第二项可以把统一见证 y 本身代入全称假设，得到 y = y + 1。"
  constructor
  · intro x
    exact ⟨x + 1, Eq.refl _⟩
  · intro he
    rcases he with ⟨y, hy⟩
    specialize hy y
    omega

Conclusion "全称量词在前，见证可以随输入变化；存在量词在前，见证必须统一选择。这个区别将直接影响后面的对局策略和算法规格。"

/-- 每个对象等于其自身。Eq.refl x 的类型是 x = x。 -/
DefinitionDoc Eq.refl as "Eq.refl" in "逻辑与等式"
NewDefinition Eq.refl
