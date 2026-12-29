import SelmerRank.HigherGenericCoordinates

/-! Recover the normalized coordinates of a projective morphism on an
affine chart, with arbitrary coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open scoped Classical
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph Parametrization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type} {R : Type} [CommRing R] [Algebra ℚ R]

local instance chartAlgebra (k : C) : Algebra ℚ (DegreeZero k) :=
  ((fromZeroRingHom (homogeneousSubmodule C ℚ) (Submonoid.powers (X k))).comp
    (constants C).toRingHom).toAlgebra

def chartCoordinate (k j : C) : DegreeZero k :=
  Away.mk _ (pivot_mem k) 1 (X j) (by simpa using pivot_mem j)

theorem chart_coordinate_pivot (k : C) : chartCoordinate k k = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [chartCoordinate,Away.val_mk]
  rw [Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul]
  simp

theorem chart_coordinate_eval (k : C) (d : ℕ) (f : MvPolynomial C ℚ)
    (hf : f.IsHomogeneous d) :
    aeval (chartCoordinate k) f = Away.mk _ (pivot_mem k) d f (by simpa using hf) := by
  let S := Localization.Away (X k : MvPolynomial C ℚ)
  let φ := algebraMap (MvPolynomial C ℚ) S
  let u := (IsLocalization.Away.algebraMap_isUnit (S := S) (X k : MvPolynomial C ℚ)).unit
  let v : C → S := fun i => φ (X i)
  have he : (algebraMap (DegreeZero k) S).comp (aeval (chartCoordinate k)).toRingHom =
      (aeval (R := ℚ) ((↑(u⁻¹) : S) • v)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        (((algebraMap (DegreeZero k) S).comp (aeval (chartCoordinate k)).toRingHom).comp MvPolynomial.C)
        ((aeval (R := ℚ) ((↑(u⁻¹) : S) • v)).toRingHom.comp MvPolynomial.C)) a
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,
        Pi.smul_apply,smul_eq_mul,chartCoordinate]
      change (chartCoordinate k j).val = _
      unfold chartCoordinate
      rw [Away.val_mk]
      rw [Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul]
      change φ (X j) = ↑(u⁻¹) * φ (X j) * φ (X k ^ 1)
      rw [pow_one]
      rw [mul_comm _ (φ (X j)),mul_assoc,show φ (X k) = ↑u from rfl,Units.inv_mul,mul_one]
  apply HomogeneousLocalization.val_injective
  change (algebraMap (DegreeZero k) S).comp (aeval (chartCoordinate k)).toRingHom f = _
  rw [he,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_def,←eval_map,
    Graph.eval_scale (hf.map _),eval_map,←aeval_def,Away.val_mk,Localization.mk_eq_mk',
    IsLocalization.eq_mk'_iff_mul_eq]
  have hφ : (aeval (R := ℚ) v).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        ((aeval (R := ℚ) v).toRingHom.comp MvPolynomial.C) (φ.comp MvPolynomial.C)) a
    · intro j
      simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,v]
  change (↑(u⁻¹) : S)^d * (aeval (R := ℚ) v).toRingHom f * φ (X k ^ d) = φ f
  rw [hφ,map_pow,show φ (X k) = ↑u from rfl,mul_comm _ (φ f),mul_assoc,←mul_pow,
    Units.inv_mul,one_pow,mul_one]


theorem chart_eval_recover (k : C) (ψ : DegreeZero k →+* R) :
    ψ = fractionEval k (aeval (ψ ∘ chartCoordinate k)).toRingHom
      (by simp [chart_coordinate_pivot]) := by
  have h : ψ.comp (aeval (R := ℚ) (chartCoordinate k)).toRingHom =
      (aeval (R := ℚ) (ψ ∘ chartCoordinate k)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        ((ψ.comp (aeval (R := ℚ) (chartCoordinate k)).toRingHom).comp MvPolynomial.C)
        ((aeval (R := ℚ) (ψ ∘ chartCoordinate k)).toRingHom.comp MvPolynomial.C)) a
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,
        Function.comp_apply]
  ext z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule C ℚ) (pivot_mem _) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [fractionEval_mk _ _ _ _ _ hhom,←chart_coordinate_eval k d f hhom]
  exact DFunLike.congr_fun h f


def normalizedProjective (v : C → R) (k : C) (hk : v k = 1) :
    fieldBase R ⟶ Proj (homogeneousSubmodule C ℚ) :=
  Spec.map (CommRingCat.ofHom (fractionEval k (aeval v).toRingHom (by simp [hk]))) ≫
    Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one

theorem normalized_projective_exists [IsLocalRing R]
    (f : fieldBase R ⟶ Proj (homogeneousSubmodule C ℚ)) :
    ∃ (v : C → R) (k : C) (hk : v k = 1), f = normalizedProjective v k hk := by
  let A := homogeneousSubmodule C ℚ
  have h : Algebra.adjoin (A 0) (Set.range (X : C → MvPolynomial C ℚ)) = ⊤ := by
    apply top_unique
    intro p _
    induction p using MvPolynomial.induction_on with
    | C r => exact (Algebra.adjoin (A 0) _).algebraMap_mem (constants C r)
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin (Set.mem_range_self i))
  have hm : f (IsLocalRing.closedPoint R) ∈ (⊤ : (Proj A).Opens) := trivial
  rw [←Proj.iSup_basicOpen_eq_top' A X (fun i => ⟨1,pivot_mem i⟩) h,
    TopologicalSpace.Opens.mem_iSup] at hm
  obtain ⟨k,hk⟩ := hm
  let g := Proj.awayι A (X k) (pivot_mem k) Nat.zero_lt_one
  have ha : Set.range f ⊆ Set.range g := by
    have he : f ⁻¹ᵁ Proj.basicOpen A (X k) = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem f hk
    rintro _ ⟨x,rfl⟩
    change f x ∈ g.opensRange
    rw [Proj.opensRange_awayι]
    change x ∈ f ⁻¹ᵁ Proj.basicOpen A (X k)
    rw [he]
    trivial
  let l := IsOpenImmersion.lift g f ha
  let ψ : DegreeZero k →+* R := (Spec.preimage l).hom
  refine ⟨ψ ∘ chartCoordinate k,k,by simp [chart_coordinate_pivot],?_⟩
  rw [normalizedProjective,← chart_eval_recover k ψ]
  change f = Spec.map (Spec.preimage l) ≫ g
  rw [Spec.map_preimage]
  exact (IsOpenImmersion.lift_fac _ _ _).symm


variable {S : Type} [CommRing S] [Algebra ℚ S]

theorem normalized_projective_map (φ : R →+* S) (v : C → R) (k : C) (hk : v k = 1) :
    Spec.map (CommRingCat.ofHom φ) ≫ normalizedProjective v k hk =
      normalizedProjective (φ ∘ v) k (by simp [hk]) := by
  rw [normalizedProjective,normalizedProjective,←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  have h : φ.comp (aeval (R := ℚ) v).toRingHom = (aeval (R := ℚ) (φ ∘ v)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_rat
        ((φ.comp (aeval (R := ℚ) v).toRingHom).comp MvPolynomial.C)
        ((aeval (R := ℚ) (φ ∘ v)).toRingHom.comp MvPolynomial.C)) a
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,
        Function.comp_apply]
  have he : φ.comp (fractionEval k (aeval (R := ℚ) v).toRingHom (by simp [hk])) =
      fractionEval k (aeval (φ ∘ v)).toRingHom (by simp [hk]) := by
    ext z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule C ℚ) (pivot_mem _) z
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    rw [RingHom.comp_apply,fractionEval_mk _ _ _ _ _ hhom,fractionEval_mk _ _ _ _ _ hhom]
    exact DFunLike.congr_fun h f
  rw [he]

theorem normalized_projective_injective (v w : C → R) (k : C) (hv : v k = 1) (hw : w k = 1)
    (h : normalizedProjective v k hv = normalizedProjective w k hw) : v = w := by
  rw [normalizedProjective,normalizedProjective,cancel_mono] at h
  have he := Spec.map_injective h
  funext i
  have hh := ConcreteCategory.congr_hom he (chartCoordinate k i)
  change fractionEval k (aeval v).toRingHom (by simp [hv]) (chartCoordinate k i) =
    fractionEval k (aeval w).toRingHom (by simp [hw]) (chartCoordinate k i) at hh
  rw [chartCoordinate,fractionEval_mk _ _ _ _ _ (isHomogeneous_X ℚ _),
    fractionEval_mk _ _ _ _ _ (isHomogeneous_X ℚ _),
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] at hh
  simpa only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] using hh


theorem projective_overlap_product (k l i : C) :
    awayMap _ (pivot_mem l) (show (X k * X l : MvPolynomial C ℚ) = _ from rfl)
      (chartCoordinate k i) *
      awayMap _ (pivot_mem k) (mul_comm (X k) (X l)) (chartCoordinate l k) =
    awayMap _ (pivot_mem k) (mul_comm (X k) (X l)) (chartCoordinate l i) := by
  rw [chartCoordinate,chartCoordinate,chartCoordinate,awayMap_mk,awayMap_mk,awayMap_mk]
  apply HomogeneousLocalization.val_injective
  rw [val_mul,Away.val_mk,Away.val_mk,Away.val_mk,Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff,Localization.r_eq_r']
  refine ⟨1,?_⟩
  simp only [Submonoid.coe_one,Submonoid.coe_mul,one_mul,pow_one]
  ring


theorem normalized_projective_ratio (v w : C → R) (k l : C) (hv : v k = 1) (hw : w l = 1)
    (h : normalizedProjective v k hv = normalizedProjective w l hw) (i : C) :
    v i * w k = w i := by
  let A := homogeneousSubmodule C ℚ
  let p := Proj.awayι A (X k) (pivot_mem k) Nat.zero_lt_one
  let q := Proj.awayι A (X l) (pivot_mem l) Nat.zero_lt_one
  let f := Spec.map (CommRingCat.ofHom (fractionEval k (aeval v).toRingHom (by simp [hv])))
  let g := Spec.map (CommRingCat.ofHom (fractionEval l (aeval w).toRingHom (by simp [hw])))
  let d := pullback.lift f g (show f ≫ p = g ≫ q from h)
  let e := Proj.pullbackAwayιIso A (pivot_mem k) Nat.zero_lt_one (pivot_mem l) Nat.zero_lt_one
    (show (X k * X l : MvPolynomial C ℚ) = _ from rfl)
  let ψ := (Spec.preimage (d ≫ e.hom)).hom
  have ha : ψ.comp (awayMap A (pivot_mem l) (show (X k * X l : MvPolynomial C ℚ) = _ from rfl)) =
      fractionEval k (aeval v).toRingHom (by simp [hv]) := by
    have he : Spec.map (Spec.preimage (d ≫ e.hom)) ≫ Spec.map (CommRingCat.ofHom
        (awayMap A (pivot_mem l) (show (X k * X l : MvPolynomial C ℚ) = _ from rfl))) = f := by
      rw [Spec.map_preimage,Category.assoc,Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left]
      exact pullback.lift_fst _ _ _
    rw [←Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hb : ψ.comp (awayMap A (pivot_mem k) (mul_comm (X k) (X l))) =
      fractionEval l (aeval w).toRingHom (by simp [hw]) := by
    have he : Spec.map (Spec.preimage (d ≫ e.hom)) ≫ Spec.map (CommRingCat.ofHom
        (awayMap A (pivot_mem k) (mul_comm (X k) (X l)))) = g := by
      rw [Spec.map_preimage,Category.assoc,Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right]
      exact pullback.lift_snd _ _ _
    rw [←Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hs := congrArg ψ (projective_overlap_product k l i)
  rw [map_mul,←RingHom.comp_apply,←RingHom.comp_apply,←RingHom.comp_apply,ha,hb,chartCoordinate,
    chartCoordinate,chartCoordinate] at hs
  simpa only [fractionEval_mk _ _ _ _ _ (isHomogeneous_X ℚ _),
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X] using hs


theorem normalized_projective_congr (v w : C → R) (k l : C) (hv : v k = 1) (hw : w l = 1)
    (h : ∀ i, v i * w k = w i) : normalizedProjective v k hv = normalizedProjective w l hw := by
  let p : MvPolynomial C ℚ := X k * X l
  have h₁ : v l * w k = 1 := (h l).trans hw
  have hp : IsUnit (aeval v p) := by
    simp only [p,map_mul,aeval_X,hv,one_mul]
    exact ⟨⟨v l,w k,h₁,(mul_comm _ _).trans h₁⟩,rfl⟩
  let ψ := (IsLocalization.Away.lift (S := Localization.Away p) p
    (g := (aeval v).toRingHom) hp).comp (algebraMap (Away (homogeneousSubmodule C ℚ) p) _)
  have ha : ψ.comp (awayMap _ (pivot_mem l) (show p = X k * X l from rfl)) =
      fractionEval k (aeval v).toRingHom (by simp [hv]) := by
    ext1 z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    rw [RingHom.comp_apply,awayMap_mk,fractionEval_mk _ _ _ _ _ hhom]
    simp only [ψ,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
      Away.val_mk,Localization.mk_eq_mk']
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,p,map_pow,map_mul,aeval_X,hv,one_mul]
    exact mul_comm _ _
  have hb : ψ.comp (awayMap _ (pivot_mem k) (show p = X l * X k from mul_comm _ _)) =
      fractionEval l (aeval w).toRingHom (by simp [hw]) := by
    ext1 z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem l) z
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    rw [RingHom.comp_apply,awayMap_mk,fractionEval_mk _ _ _ _ _ hhom]
    simp only [ψ,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
      Away.val_mk,Localization.mk_eq_mk']
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    have he : w = w k • v := funext fun i => (h i).symm.trans (mul_comm _ _)
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,p,map_pow,map_mul,aeval_X,hv,one_mul,one_pow,
      mul_one]
    change _ = _ * aeval w f
    have he' : aeval w f = (w k)^d * aeval v f := by
      conv_lhs => rw [he]
      simp only [aeval_def,←eval_map]
      exact Graph.eval_scale (hhom.map (algebraMap ℚ R)) (w k) v
    rw [he',←mul_assoc,←mul_pow,h₁,one_pow,one_mul]
  rw [normalizedProjective,normalizedProjective,←ha,←hb]
  generalize ψ = ψ₀
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,
    Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,
    Proj.SpecMap_awayMap_awayι]


theorem normalized_projective_iff (v w : C → R) (k l : C) (hv : v k = 1) (hw : w l = 1) :
    normalizedProjective v k hv = normalizedProjective w l hw ↔ ∀ i, v i * w k = w i :=
  ⟨normalized_projective_ratio v w k l hv hw,normalized_projective_congr v w k l hv hw⟩

theorem normalized_line_iff (v w : Bool → R) (k l : Bool) (hv : v k = 1) (hw : w l = 1) :
    normalizedProjective v k hv = normalizedProjective w l hw ↔
      v true * w false - v false * w true = 0 := by
  rw [normalized_projective_iff,sub_eq_zero]
  cases k <;> simp only [Bool.forall_bool,hv,one_mul] <;> tauto

theorem normalized_line_quotient (J : Ideal R) (v w : Bool → R) (k l : Bool)
    (hv : v k = 1) (hw : w l = 1) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ normalizedProjective v k hv =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ normalizedProjective w l hw ↔
      v true * w false - v false * w true ∈ J := by
  rw [normalized_projective_map,normalized_projective_map,normalized_line_iff]
  simp only [Function.comp_apply,←map_mul,←map_sub,Ideal.Quotient.eq_zero_iff_mem]

end SelmerRank.HigherRecord
