import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 9
Title "挑战：在商集上唯一定义函数"
Introduction "档案室准备将每个等价类压缩为一个商集元素。原函数 f 在等价输入上取值一致，因此有希望只根据商集元素计算结果。\n\n`Quotient r` 是按 r 取商的类型，`Quotient.mk r x` 表示 x 的商类。这是独立综合挑战，请证明满足指定代表元取值的商集函数存在且唯一。"

Statement {α β : Type*} (r : Setoid α) (f : α → β) (h : ∀ x y, r x y → f x=f y) : ∃! g : Quotient r → β, ∀ x, g (Quotient.mk r x)=f x := by
  refine ⟨Quotient.lift f (fun x y hxy => h x y hxy), ?_, ?_⟩
  · intro x
    rfl
  · intro g hg
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact hg x

Conclusion "`Quotient.lift` 利用 f 尊重等价关系的证明构造新函数；唯一性来自每个商类都有代表元。原函数在类内恒定是这一分解能够成立的关键。"

/-- 把彼此等价的元素识别为同一个元素的类型。 -/
DefinitionDoc Quotient as "Quotient" in "集合与划分"

/-- 将一个代表元送到商集。 -/
DefinitionDoc Quotient.mk as "Quotient.mk" in "集合与划分"

/-- 让在等价类上取值不变的函数降到商集。 -/
DefinitionDoc Quotient.lift as "Quotient.lift" in "集合与划分"

/-- 要证明每个商元素的性质，可以考察任一代表元。 -/
TheoremDoc Quotient.inductionOn as "Quotient.inductionOn" in "集合与划分"
NewDefinition Quotient Quotient.mk Quotient.lift

/-- 若两个函数在任意输入点的值相同，它们作为函数就相等。 -/
TheoremDoc funext as "funext" in "集合与划分"
NewTheorem Quotient.inductionOn funext
