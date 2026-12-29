import SelmerRank.WeilBeta

/-! Passing from a finite set of representatives for the ambient product
to the determinant kernel and then to its quotient. At equal ambient
indices the discrepancy of the two rational determinants is integral.
A commuting diagonal split corrects it without changing the compact
double coset. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
noncomputable section
open scoped Classical

namespace SelmerRank.WeilBeta
variable {H R N A B G T I : Type}
  [Group H] [Group R] [Group N] [Group A] [Group B] [Group G] [CommGroup T]

/-- A finite cover by translates stable under the determinant split. -/
structure FiniteCover (ι : N →* H) (p : N →* A × B) (δ : G →* A × B) (U : Subgroup B)
    (ρ : R →* H) (χ : R →* T) (s : T →* R) (σ : H →* H) (V : Subgroup H) (b : I → H) : Prop where
  onto : Function.Surjective p
  integral : ∀ x, ι x ∈ V → (p x).2 ∈ U
  kills : ∀ x, σ (ι x) = 1
  preserves : ∀ x ∈ V, σ x ∈ V
  split : ∀ t, χ (s t) = t
  natural : ∀ a, σ (ρ a) = ρ (s (χ a))
  lift : ∀ a, χ a = 1 → ∃ x g, ι x = ρ a ∧ p x = δ g
  commutes : ∀ i t, Commute (b i) (ρ (s t))
  covers : ∀ x, ∃ i a, ι x * ρ a * (b i)⁻¹ ∈ V

variable {ι : N →* H} {p : N →* A × B} {δ : G →* A × B} {U : Subgroup B}
  {ρ : R →* H} {χ : R →* T} {s : T →* R} {σ : H →* H} {V : Subgroup H} {b : I → H}
  (C : FiniteCover ι p δ U ρ χ s σ V b)

include C in
theorem corrected_integral {x y : N} {a d : R} {i : I}
    (hx : ι x * ρ a * (b i)⁻¹ ∈ V) (hy : ι y * ρ d * (b i)⁻¹ ∈ V) :
    ρ (s (χ d * (χ a)⁻¹)) ∈ V := by
  have h := C.preserves _ (V.mul_mem hy (V.inv_mem hx))
  rw [show ι y * ρ d * (b i)⁻¹ * (ι x * ρ a * (b i)⁻¹)⁻¹ =
      ι y * ρ d * (ρ a)⁻¹ * (ι x)⁻¹ by group] at h
  simp only [map_mul,map_inv,C.kills,C.natural,one_mul,inv_one,mul_one] at h
  simpa only [map_mul,map_inv] using h

include C in
theorem same_class {x y : N} {a d : R} {i : I}
    (hx : ι x * ρ a * (b i)⁻¹ ∈ V) (hy : ι y * ρ d * (b i)⁻¹ ∈ V) :
    classOf δ U (p x).2 = classOf δ U (p y).2 := by
  let t := χ d * (χ a)⁻¹
  have ht : χ (a * s t * d⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,C.split]
    unfold t
    rw [mul_left_comm, mul_inv_cancel, mul_one, mul_inv_cancel]
  obtain ⟨z,g,hz,hg⟩ := C.lift _ ht
  have hu : ι (x*z*y⁻¹) ∈ V := by
    rw [map_mul,map_mul,map_inv,hz,map_mul,map_mul,map_inv]
    have he : ι x * (ρ a * ρ (s t) * (ρ d)⁻¹) * (ι y)⁻¹ =
        (ι x * ρ a * (b i)⁻¹) * ρ (s t) * (ι y * ρ d * (b i)⁻¹)⁻¹ := by
      rw [mul_assoc (ι x * ρ a) (b i)⁻¹, (C.commutes i t).inv_left.eq]
      group
    rw [he]
    exact V.mul_mem (V.mul_mem hx (corrected_integral C hx hy)) (V.inv_mem hy)
  have hw := C.integral _ hu
  rw [map_mul,map_mul,map_inv,hg,Prod.snd_mul,Prod.snd_mul,Prod.snd_inv] at hw
  apply DoubleCoset.eq.mpr
  refine ⟨_,U.inv_mem hw,_,⟨g,rfl⟩,?_⟩
  change (p y).2 = ((p x).2 * (δ g).2 * (p y).2⁻¹)⁻¹ * (p x).2 * (δ g).2
  group

include C in
theorem class_embedding : Nonempty (Classes δ U ↪ I) := by
  choose f hf using fun q : Classes δ U => C.onto (1,representative q)
  choose j a hj using fun q => C.covers (f q)
  refine ⟨⟨j,?_⟩⟩
  intro q r hqr
  have hq := hj q
  rw [hqr] at hq
  have he := same_class C hq (hj r)
  rw [hf,hf,class_representative,class_representative] at he
  exact he

include C in
theorem class_finite [Finite I] : Finite (Classes δ U) := by
  obtain ⟨e⟩ := class_embedding C
  exact Finite.of_injective e e.injective

end SelmerRank.WeilBeta
