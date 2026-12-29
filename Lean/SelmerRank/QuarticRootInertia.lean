import SelmerRank.QuarticRootReduction
import SelmerRank.LocalGoodModel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Classical NumberField MatrixGroups

namespace SelmerRank

theorem BinaryQuartic.map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : BinaryQuartic R) (φ : R→+*S) (ψ : S→+*T) :
    (f.map φ).map ψ=f.map (ψ.comp φ) := rfl

theorem BinaryQuartic.map_eval_ring {R S : Type} [CommRing R] [CommRing S]
    (f : BinaryQuartic R) (φ : R→+*S) (x y : R) :
    (f.map φ).eval (φ x) (φ y)=φ (f.eval x y) := by
  simp [BinaryQuartic.eval,BinaryQuartic.map,map_add,map_mul,map_pow]

theorem BinaryQuartic.map_reverse {R S : Type} [CommRing R] [CommRing S]
    (f : BinaryQuartic R) (φ : R→+*S) : f.reverse.map φ=(f.map φ).reverse := rfl

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "L" => LocalField v
local notation "Ω" => AlgebraicClosure (LocalField v)
local notation "j" => algebraMap (LocalField v) Ω

def aboveQuartic (A : AboveCompletion v) (f : BinaryQuartic (LocalIntegers v)) : BinaryQuartic A.val :=
  f.map (aboveCompletionMap v A)

theorem aboveQuartic_baseChange (A : AboveCompletion v) (f : BinaryQuartic (LocalIntegers v)) :
    (aboveQuartic v A f).map A.val.subtype=(f.map (LocalIntegers v).subtype).map j := rfl

theorem aboveQuartic_disc_unit (A : AboveCompletion v) (f : BinaryQuartic (LocalIntegers v))
    (h : IsUnit f.discInvariant) :
    IsLocalRing.residue A.val (aboveQuartic v A f).discInvariant≠0 := by
  unfold aboveQuartic
  rw [BinaryQuartic.map_discInvariant]
  exact ((h.map (aboveCompletionMap v A)).map (IsLocalRing.residue A.val)).ne_zero

theorem aboveQuartic_affine_root_fixed (A : AboveCompletion v)
    (f : BinaryQuartic (LocalIntegers v)) (hd : IsUnit f.discInvariant)
    (σ : A.val.inertiaSubgroup L) (x : Ω) (hx : x∈A.val)
    (hr : ((f.map (LocalIntegers v).subtype).map j).eval x 1=0) :
    σ.val.val x=x := by
  let g := aboveQuartic v A f
  let x₀ : A.val := ⟨x,hx⟩
  let x₁ : A.val := ⟨σ.val.val x,(inertia_mem_valuationRing_iff A.val σ x).mpr hx⟩
  have h0 : g.eval x₀ 1=0 := by
    apply A.val.subtype_injective
    rw [← g.map_eval_ring A.val.subtype,map_one,map_zero]
    change ((aboveQuartic v A f).map A.val.subtype).eval x 1=0
    rw [aboveQuartic_baseChange]
    exact hr
  have h1 : g.eval x₁ 1=0 := by
    apply A.val.subtype_injective
    rw [← g.map_eval_ring A.val.subtype,map_one,map_zero]
    change ((aboveQuartic v A f).map A.val.subtype).eval (σ.val.val x) 1=0
    rw [aboveQuartic_baseChange]
    have he := ((f.map (LocalIntegers v).subtype).map j).map_eval σ.val.val.toRingHom x 1
    rw [BinaryQuartic.map_base_fixed,hr,map_zero,map_one] at he
    exact he
  have hx' := BinaryQuartic.affine_root_reduction_injective g (IsLocalRing.residue A.val)
    (aboveQuartic_disc_unit v A f hd) x₁ x₀ h1 h0 (inertia_residue_coord A.val σ x hx)
  exact congrArg Subtype.val hx'

theorem aboveQuartic_all_affine_roots_fixed (A : AboveCompletion v)
    (f : BinaryQuartic (LocalIntegers v)) (hd : IsUnit f.discInvariant)
    (σ : A.val.inertiaSubgroup L) (x : Ω)
    (hr : ((f.map (LocalIntegers v).subtype).map j).eval x 1=0) :
    σ.val.val x=x := by
  rcases A.val.mem_or_inv_mem x with hx|hx
  · exact aboveQuartic_affine_root_fixed v A f hd σ x hx hr
  · by_cases hzero : x=0
    · rw [hzero,map_zero]
    · have hr' : ((f.reverse.map (LocalIntegers v).subtype).map j).eval x⁻¹ 1=0 := by
        rw [BinaryQuartic.map_reverse,BinaryQuartic.map_reverse,BinaryQuartic.reverse_eval]
        have he := ((f.map (LocalIntegers v).subtype).map j).eval_smul x⁻¹ x 1
        rw [inv_mul_cancel₀ hzero,mul_one,hr,mul_zero] at he
        exact he
      have hh := aboveQuartic_affine_root_fixed v A f.reverse
        (by rwa [BinaryQuartic.reverse_discInvariant]) σ x⁻¹ hx hr'
      rw [map_inv₀] at hh
      exact inv_injective hh

theorem aboveQuartic_projective_roots_fixed (A : AboveCompletion v)
    (f : BinaryQuartic (LocalIntegers v)) (hd : IsUnit f.discInvariant)
    (σ : A.val.inertiaSubgroup L) (p : ProjectiveLinePoint Ω)
    (hp : p∈((f.map (LocalIntegers v).subtype).map j).projectiveRoots) :
    projectiveLineGaloisMap σ.val.val p=p := by
  rcases projectivePoint_eq_infinity_or_affine p with h|⟨x,h⟩
  · rw [h,projectiveLineGaloisMap_infinity]
  · rw [h,BinaryQuartic.mem_projectiveRoots_affine] at hp
    rw [h,projectiveLineGaloisMap_affine,aboveQuartic_all_affine_roots_fixed v A f hd σ x hp]

end SelmerRank
