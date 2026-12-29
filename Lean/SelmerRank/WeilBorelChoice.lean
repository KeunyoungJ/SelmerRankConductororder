import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Borel choice in a finite family of injective charts. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option Elab.async false
noncomputable section
open Set MeasureTheory
open scoped Classical

namespace SelmerRank.WeilBorelChoice

variable {X Y J : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] [Fintype J]

theorem selector {p : X → Y} (hp : Measurable p) (S : J → Set X)
    (hm : ∀ i, MeasurableSet (S i)) (hi : ∀ i, InjOn p (S i))
    (hc : ∀ y : Y, ∃ i : J, y ∈ p '' S i) :
    ∃ s : Y → X, Measurable s ∧ (∀ y, p (s y) = y) ∧ ∀ y, ∃ i : J, s y ∈ S i := by
  let r := Fintype.equivFin J
  let M (i : J) : Set Y := p '' S i
  let D (i : J) : Set Y := M i ∩ ⋂ j : J, {y | r i ≤ r j ∨ y ∉ M j}
  have hM (i : J) : MeasurableSet (M i) := (hm i).image_of_measurable_injOn hp (hi i)
  have hD (i : J) : MeasurableSet (D i) := by
    refine (hM i).inter (MeasurableSet.iInter fun j => ?_)
    by_cases h : r i ≤ r j
    · simp [h]
    · simp only [h,false_or]
      exact (hM j).compl
  have hmin (y : Y) : ∃ i : J, y ∈ D i := by
    let A := Finset.univ.filter (fun i => y ∈ M i)
    obtain ⟨j,hj⟩ := hc y
    have ha : A.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    obtain ⟨i,hi,hle⟩ := A.exists_min_image r ha
    refine ⟨i,(Finset.mem_filter.mp hi).2,mem_iInter.mpr fun j => ?_⟩
    by_cases h : y ∈ M j
    · exact Or.inl (hle j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · exact Or.inr h
  have huniq {y : Y} {i j : J} (a : y ∈ D i) (b : y ∈ D j) : i = j := by
    apply r.injective
    exact le_antisymm ((mem_iInter.mp a.2 j : r i ≤ r j ∨ y ∉ M j).resolve_right (not_not.mpr b.1))
      ((mem_iInter.mp b.2 i : r j ≤ r i ∨ y ∉ M i).resolve_right (not_not.mpr a.1))
  choose i h using hmin
  have hex (y : Y) : ∃ x ∈ S (i y), p x = y := (h y).1
  choose s hs he using hex
  refine ⟨s,?_,he,fun y => ⟨i y,hs y⟩⟩
  intro U hU
  have e : s ⁻¹' U = ⋃ j : J, D j ∩ p '' (S j ∩ U) := by
    ext y
    constructor
    · exact fun hy => mem_iUnion.mpr ⟨i y,h y,s y,⟨hs y,hy⟩,he y⟩
    · intro hy
      obtain ⟨j,hj,x,⟨hx,hx'⟩,hy'⟩ := mem_iUnion.mp hy
      have hj' := huniq hj (h y)
      subst j
      have eq := hi (i y) hx (hs y) (hy'.trans (he y).symm)
      change s y ∈ U
      exact eq ▸ hx'
  rw [e]
  exact MeasurableSet.iUnion fun j => (hD j).inter
    (((hm j).inter hU).image_of_measurable_injOn hp ((hi j).mono inter_subset_left))

end SelmerRank.WeilBorelChoice
