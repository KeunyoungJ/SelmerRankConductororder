import SelmerRank.HigherKramerLocal
import SelmerRank.HigherRamifiedPointMap
import SelmerRank.ArchHilbert
import SelmerRank.QuarticArchKummerMass

/-! The point norm over the nonsplit quadratic extension at a real
place has exactly the image of doubling. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [CharZero F] (d : Fˣ) (h : ∀ x : F, x^2 ≠ d.val)

omit [CharZero F] in
theorem real_quadratic_closed (e : F ≃+* ℝ) : IsAlgClosed (QuadraticField d h) := by
  have hd : e d.val < 0 := by
    by_contra! hn
    exact h (e.symm (Real.sqrt (e d.val))) (e.injective (by rw [map_pow,e.apply_symm_apply,Real.sq_sqrt hn]))
  let t := Real.sqrt (-e d.val)
  have ht : t^2 = -e d.val := Real.sq_sqrt (neg_nonneg.mpr hd.le)
  have ht₀ : t ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hd)).ne'
  let j := Complex.ofRealHom.comp e.toRingHom
  let z := (t:ℂ)*Complex.I
  have hz : (quadraticPolynomial d).eval₂ j z = 0 := by
    rw [quadraticPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,sub_eq_zero]
    simp [z,j,mul_pow,Complex.I_sq,←Complex.ofReal_pow,ht]
  let g : QuadraticField d h →+* ℂ := AdjoinRoot.lift j z hz
  have hg : Function.Surjective g := by
    intro w
    refine ⟨algebraMap F _ (e.symm w.re) + algebraMap F _ (e.symm (w.im/t)) * quadraticRoot d h,?_⟩
    rw [map_add,map_mul,show g (quadraticRoot d h) = z from AdjoinRoot.lift_root hz,
      show g (algebraMap F _ (e.symm w.re)) = (w.re:ℂ) by simp [g,j],
      show g (algebraMap F _ (e.symm (w.im/t))) = ((w.im/t:ℝ):ℂ) by simp [g,j]]
    rw [show z=(t:ℂ)*Complex.I from rfl,←mul_assoc,←Complex.ofReal_mul,div_mul_cancel₀ _ ht₀]
    exact Complex.re_add_im w
  exact IsAlgClosed.of_ringEquiv ℂ _ (RingEquiv.ofBijective g ⟨g.injective,hg⟩).symm

theorem real_norm_range (e : F ≃+* ℝ) (W : WeierstrassCurve F) [W.IsElliptic] :
    (ellipticNorm (L:=QuadraticField d h) W).range = (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range := by
  let : IsAlgClosed (QuadraticField d h) := real_quadratic_closed d h e
  let : CharZero (QuadraticField d h) := charZero_of_injective_algebraMap (algebraMap F _).injective
  ext Q
  constructor
  · rintro ⟨P,rfl⟩
    obtain ⟨T,hT⟩ := geometric_doubling_surjective (W⁄(QuadraticField d h)) P
    exact ⟨ellipticNorm W T,by rw [←hT]; exact (map_nsmul (ellipticNorm W) 2 T).symm⟩
  · rintro ⟨P,rfl⟩
    exact ⟨finiteExtensionPointMap W P,by rw [ellipticNorm_of_base,quadraticField_finrank]; rfl⟩

theorem real_norm_quotient (e : F ≃+* ℝ) (W : WeierstrassCurve F) [W.IsElliptic] :
    letI := e.toRingHom.toAlgebra
    Nat.card (quadraticNormQuotient d h W) = Nat.card (DivisionQuotient (W⁄ℝ).toAffine.Point 2) := by
  let := e.toRingHom.toAlgebra
  let f := finiteExtensionPointMap (L:=ℝ) W
  have hf := field_point_map_bijective W e.surjective
  have hi : (ellipticNorm (L:=QuadraticField d h) W).range.map f =
      (nsmulAddMonoidHom (α:=(W⁄ℝ).toAffine.Point) 2).range := by
    rw [real_norm_range d h e W]
    ext Q
    constructor
    · rintro ⟨_,⟨P,rfl⟩,rfl⟩
      exact ⟨f P,(map_nsmul f 2 P).symm⟩
    · rintro ⟨P,rfl⟩
      obtain ⟨Q,rfl⟩ := hf.2 P
      exact ⟨_,⟨Q,rfl⟩,map_nsmul f 2 Q⟩
  have hk : f.ker ≤ (ellipticNorm (L:=QuadraticField d h) W).range := by
    intro P hP
    rw [AddMonoidHom.mem_ker] at hP
    exact (hf.1 (hP.trans (map_zero f).symm)).symm ▸ zero_mem _
  exact Nat.card_congr (normReductionEquiv _ f hf.2 hi hk).toEquiv

theorem real_norm_parity (e : F ≃+* ℝ) (a b : F) (hd : (localShort a b).Δ ≠ 0) :
    (quadraticNormDimension d h (localShort a b) : ZMod 2) = normBit d (-1 * Units.mk0 _ hd) := by
  let W := localShort a b
  let : Algebra F ℝ := e.toRingHom.toAlgebra
  let : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hd)
  let : (W⁄ℝ).IsShortNF := ⟨by simp [W,localShort,WeierstrassCurve.baseChange],
    by simp [W,localShort,WeierstrassCurve.baseChange],by simp [W,localShort,WeierstrassCurve.baseChange]⟩
  have hd' : (W⁄ℝ).Δ = e W.Δ := map_Δ _ _
  have hn : (W⁄ℝ).Δ ≠ 0 := hd' ▸ (map_ne_zero_iff _ e.injective).mpr hd
  have hd₀ : e d.val < 0 := by
    by_contra! ht
    exact h (e.symm (Real.sqrt (e d.val))) (e.injective (by rw [map_pow,e.apply_symm_apply,Real.sq_sqrt ht]))
  have he := real_norm_quotient d h e W
  rw [←Nat.card_congr (QuarticPoint.solubleOrbitEquiv (W⁄ℝ))] at he
  rw [←normBit_ringEquiv e,realNormBit]
  have hx : (Units.map e.toMonoidHom (-1 * Units.mk0 _ hd)).val = -(W⁄ℝ).Δ := by
    rw [hd']
    change e (-(1:F)*W.Δ) = _
    rw [map_mul,map_neg,map_one,neg_mul,one_mul]
  rw [hx]
  rcases lt_or_gt_of_ne hn with hn'|hn'
  · rw [QuarticPoint.real_orbit_card_neg _ hn'] at he
    rw [quadratic_dimension_of_card d h W 0 (by rw [he,pow_zero])]
    rw [ite_eq_right (fun h' => (show ¬ -(W⁄ℝ).Δ < 0 by linarith) h'.2),Nat.cast_zero]
  · rw [QuarticPoint.real_orbit_card_pos _ hn'] at he
    rw [quadratic_dimension_of_card d h W 1 (by rw [he,pow_one])]
    rw [ite_eq_left ⟨hd₀,neg_lt_zero.mpr hn'⟩,Nat.cast_one]

theorem kramer_arch_direct (K : Type) [Field K] [NumberField K] :
    KramerTunnellArchInput K := by
  intro v a b d h hd
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
  by_cases hv : v.IsReal
  · exact real_norm_parity d h (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv) a b hd
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (v.isReal_or_isComplex.resolve_left hv)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (e d.val) (by decide : 0 < 2)
  exact (h (e.symm x) (e.injective (by rw [map_pow,e.apply_symm_apply,hx]))).elim

end SelmerRank.HigherRecord
