import SelmerRank.LocalSquareClasses

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SelmerRank
open QuadraticTransfer

variable {F : Type} [Field F] [CharZero F]

abbrev ContinuousQuadraticCharacter (F : Type) [Field F] :=
  {χ : GaloisAut F →* Multiplicative (ZMod 2) // IsLocallyConstant (fun σ => bit χ σ)}

theorem quadraticBit_zero_iff_root_fixed (d : Fˣ) (r : AlgebraicClosure F)
    (hr : r^2=algebraMap F (AlgebraicClosure F) (d:F)) (σ : GaloisAut F) :
    bit (quadraticGaloisCharacter d) σ = 0 ↔ σ r = r := by
  change quadraticGaloisBit d σ=0 ↔ _
  rw [quadraticGaloisBit_eq_zero]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans (geometricSquareRoot_sq d).symm) with he|he
  · rw [he]
  · rw [he,map_neg,neg_inj]

theorem quadraticCharacter_eq_of_squareClass (d e : Fˣ) (h : squareClass d = squareClass e) :
    quadraticGaloisCharacter d = quadraticGaloisCharacter e := by
  obtain ⟨a,ha⟩ := (QuotientGroup.eq_iff_div_mem.mp h : d/e ∈ squares F)
  have hd : (d:F)=(a:F)^2*(e:F) := by
    have he := congrArg (fun u : Fˣ => (u:F)) ha
    simp only [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val] at he
    exact (div_eq_iff (Units.ne_zero e)).mp he.symm
  let r := algebraMap F (AlgebraicClosure F) (a:F)*geometricSquareRoot e
  have hr : r^2=algebraMap F (AlgebraicClosure F) (d:F) := by
    dsimp [r]
    rw [mul_pow,geometricSquareRoot_sq,← map_pow,← map_mul,← hd]
  ext σ
  apply Multiplicative.toAdd.injective
  change bit (quadraticGaloisCharacter d) σ = bit (quadraticGaloisCharacter e) σ
  have he : bit (quadraticGaloisCharacter d) σ=0 ↔ bit (quadraticGaloisCharacter e) σ=0 := by
    change bit (quadraticGaloisCharacter d) σ=0 ↔ quadraticGaloisBit e σ=0
    rw [quadraticBit_zero_iff_root_fixed d r hr,quadraticGaloisBit_eq_zero]
    dsimp [r]
    rw [map_mul,AlgEquiv.commutes,mul_right_inj' ((map_ne_zero _).mpr (Units.ne_zero a))]
  exact (show ∀ a b : ZMod 2, (a=0 ↔ b=0) → a=b by decide) _ _ he

/-- Every continuous quadratic character is cut out by the square
root of an element of the base field. This includes the trivial character. -/
theorem quadraticCharacter_exists_squareClass (χ : ContinuousQuadraticCharacter F) :
    ∃ d : Fˣ, quadraticGaloisCharacter d = χ.1 := by
  by_cases ht : ∃ τ, bit χ.1 τ=1
  · obtain ⟨τ,hτ⟩ := ht
    let H : ClosedSubgroup (GaloisAut F) :=
      ⟨χ.1.ker,χ.1.ker.isClosed_of_isOpen (by
        change IsOpen {σ | χ.1 σ=1}
        have he : {σ | χ.1 σ=1}={σ | bit χ.1 σ=0} := by
          ext σ
          exact ⟨fun h => congrArg Multiplicative.toAdd h,
            fun h => Multiplicative.toAdd.injective h⟩
        rw [he]
        exact χ.2.isOpen_fiber 0)⟩
    let L := IntermediateField.fixedField H.1
    have hfix : L.fixingSubgroup=χ.1.ker := InfiniteGalois.fixingSubgroup_fixedField H
    have hnot : τ ∉ L.fixingSubgroup := by
      rw [hfix]
      intro h
      have he := congrArg Multiplicative.toAdd h
      change bit χ.1 τ=0 at he
      rw [hτ] at he
      exact one_ne_zero he
    have hx : ∃ x : L, τ x.val≠x.val := by
      by_contra! h
      apply hnot
      intro x
      exact h x
    obtain ⟨x,hx⟩ := hx
    have hk (σ : GaloisAut F) (hσ : bit χ.1 σ=0) : σ x.val=x.val := by
      have hs : σ ∈ L.fixingSubgroup := by
        rw [hfix]
        exact Multiplicative.toAdd.injective hσ
      exact hs x
    have hkτ (σ : GaloisAut F) (hσ : bit χ.1 σ=0) : σ (τ x.val)=τ x.val := by
      have hf := hk (τ⁻¹*σ*τ) (by rw [bit_mul,bit_mul,bit_inv,hσ,add_zero,neg_add_cancel])
      have he := congrArg (fun a => τ a) hf
      change (τ*(τ⁻¹*σ*τ)) x.val = τ x.val at he
      rw [show τ*(τ⁻¹*σ*τ)=σ*τ by group] at he
      exact he
    let y := x.val-τ x.val
    have hy : y≠0 := sub_ne_zero.mpr (Ne.symm hx)
    have hker (σ : GaloisAut F) (hσ : bit χ.1 σ=0) : σ y=y := by
      dsimp [y]
      rw [map_sub,hk σ hσ,hkτ σ hσ]
    have hyτ : τ y= -y := by
      have h2 := hk (τ*τ) (by rw [bit_mul,hτ]; decide)
      change τ (τ x.val)=x.val at h2
      dsimp [y]
      rw [map_sub,h2]
      ring
    have hneg (σ : GaloisAut F) (hσ : bit χ.1 σ=1) : σ y= -y := by
      have hf := hker (τ⁻¹*σ) (by rw [bit_mul,bit_inv,hτ,hσ,neg_add_cancel])
      have he := congrArg (fun a => τ a) hf
      change (τ*(τ⁻¹*σ)) y=τ y at he
      rw [show τ*(τ⁻¹*σ)=σ by group,hyτ] at he
      exact he
    have hsq (σ : GaloisAut F) : σ (y^2)=y^2 := by
      rw [map_pow]
      rcases (show bit χ.1 σ=0 ∨ bit χ.1 σ=1 from (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) _) with hs|hs
      · rw [hker σ hs]
      · rw [hneg σ hs,neg_sq]
    obtain ⟨d,hd⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (y^2)).mpr hsq
    have hd₀ : d≠0 := by
      intro he
      rw [he,map_zero] at hd
      exact (pow_ne_zero 2 hy) hd.symm
    let a := Units.mk0 d hd₀
    refine ⟨a,?_⟩
    ext σ
    apply Multiplicative.toAdd.injective
    change bit (quadraticGaloisCharacter a) σ=bit χ.1 σ
    have he : bit (quadraticGaloisCharacter a) σ=0 ↔ bit χ.1 σ=0 := by
      rw [quadraticBit_zero_iff_root_fixed a y hd.symm]
      constructor
      · intro hf
        by_contra hn
        have hn' := (show ∀ z : ZMod 2, z≠0 → z=1 by decide) _ hn
        have hzero : (2:AlgebraicClosure F)*y=0 := by
          have hs := hneg σ hn'
          rw [hf] at hs
          linear_combination hs
        exact (mul_ne_zero (by norm_num) hy) hzero
      · exact hker σ
    exact (show ∀ a b : ZMod 2, (a=0 ↔ b=0) → a=b by decide) _ _ he
  · refine ⟨1,?_⟩
    ext σ
    apply Multiplicative.toAdd.injective
    change bit (quadraticGaloisCharacter (1:Fˣ)) σ=bit χ.1 σ
    rw [(quadraticBit_zero_iff_root_fixed (1:Fˣ) 1 (by simp) σ).mpr (map_one σ)]
    by_contra hn
    apply ht
    refine ⟨σ,?_⟩
    exact (show ∀ z : ZMod 2, 0≠z → z=1 by decide) _ hn

def squareClassCharacter : SquareClasses F → ContinuousQuadraticCharacter F :=
  Quotient.lift (fun d => ⟨quadraticGaloisCharacter d,quadraticGaloisCharacter_locallyConstant d⟩)
    (by intro d e h; exact Subtype.ext (quadraticCharacter_eq_of_squareClass d e (Quotient.sound h)))

theorem squareClassCharacter_surjective :
    Function.Surjective (squareClassCharacter (F:=F)) := by
  intro χ
  obtain ⟨d,hd⟩ := quadraticCharacter_exists_squareClass χ
  exact ⟨squareClass d,Subtype.ext hd⟩

theorem finite_quadraticCharacters [Finite (SquareClasses F)] :
    Finite (ContinuousQuadraticCharacter F) :=
  Finite.of_surjective _ squareClassCharacter_surjective

end SelmerRank
