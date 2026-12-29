import SelmerRank.WeilBetaFinite

/-! Actual representatives obtained by correcting a diagonal pair.
The ambient indices may repeat a class in the quotient. We choose one
index over each class before summing or counting orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open scoped Classical

namespace SelmerRank.WeilBeta
variable {H R N A B G T I : Type}
  [Group H] [Group R] [Group N] [Group A] [Group B] [Group G] [CommGroup T]
  {ι : N →* H} {p : N →* A × B} {δ : G →* A × B} {U : Subgroup B}
  {ρ : R →* H} {χ : R →* T} {s : T →* R} {σ : H →* H} {V : Subgroup H} {b : I → H}
  (C : FiniteCover ι p δ U ρ χ s σ V b)

include C in
theorem corrected_cover (β : I → N) (hβ : ∀ i, ι (β i) = (σ (b i))⁻¹ * b i) :
    Function.Surjective (fun i => classOf δ U (p (β i)).2) := by
  intro q
  obtain ⟨x,hx⟩ := C.onto (1,representative q)
  obtain ⟨i,a,ha⟩ := C.covers x
  have hb : ι (β i) * ρ (s (χ a)) * (b i)⁻¹ ∈ V := by
    have hc := (C.commutes i (χ a)).map σ
    rw [C.natural,C.split] at hc
    have h := C.preserves _ ha
    rw [map_mul,map_mul,map_inv,C.kills,C.natural,one_mul] at h
    rw [hβ,mul_assoc _ (b i), (C.commutes i (χ a)).eq,←mul_assoc,hc.inv_left.eq,
      mul_inv_cancel_right]
    exact h
  refine ⟨i,(same_class C hb ha).trans ?_⟩
  rw [hx,class_representative]

variable {β : Classes δ U → B}

theorem representative_cover (hβ : ∀ q, classOf δ U (β q) = q) (x : B) :
    ∃ q, ∃ u : U, ∃ g : G, x = (u : B) * β q * finite δ g := by
  let q := classOf δ U x
  obtain ⟨u,hu,_,⟨g,rfl⟩,he⟩ := DoubleCoset.eq.mp (hβ q)
  exact ⟨q,⟨u,hu⟩,g,he⟩

theorem representative_unique (hβ : ∀ q, classOf δ U (β q) = q)
    (q r : Classes δ U) (h : ∃ u : U, ∃ g : G, β r = (u : B) * β q * finite δ g) : q = r := by
  obtain ⟨u,g,he⟩ := h
  have hc : classOf δ U (β q) = classOf δ U (β r) :=
    DoubleCoset.eq.mpr ⟨u.val,u.property,_,⟨g,rfl⟩,he⟩
  rwa [hβ,hβ] at hc

end SelmerRank.WeilBeta
