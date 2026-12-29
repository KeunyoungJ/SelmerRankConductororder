import SelmerRank.HigherFisherTrace

/-! A generic model over a field of rational functions is in the orbit of a short section with the two coefficients given by its invariants. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

open MvPolynomial
variable [CharZero F]

def traceShortA (x : Fin 50 → F) := pfaffianInvariantEval (tracePolynomial 4) x / (-4085760)
def traceShortB (x : Fin 50 → F) := pfaffianInvariantEval (tracePolynomial 6) x / (-11346739200)

theorem trace_short_values (x : Fin 50 → F) (a b : F) (g h : M)
    (hχ : g.det*h.det^2 = 1) (he : pfaffianVectorTransform x g h = SectionKernel.pfaffianSection a b) :
    traceShortA x = a ∧ traceShortB x = b := by
  have hg : g.det ≠ 0 := left_ne_zero_of_mul (hχ.trans_ne one_ne_zero)
  have hh : h.det ≠ 0 := fun h₀ => (hχ.trans_ne one_ne_zero) (by rw [h₀,zero_pow (by decide),mul_zero])
  have h₄ := trace_power_relative x g h hg hh 4 (by decide)
  have h₆ := trace_power_relative x g h hg hh 6 (by decide)
  rw [hχ,one_pow,one_mul,he,←trace_polynomial_eval,←trace_polynomial_eval,(trace_short_section a b).1] at h₄
  rw [hχ,one_pow,one_mul,he,←trace_polynomial_eval,←trace_polynomial_eval,(trace_short_section a b).2] at h₆
  unfold traceShortA traceShortB
  constructor
  · rw [←h₄]; field_simp
  · rw [←h₆]; field_simp

theorem trace_inverse_transform (x y : Fin 50 → F) (g h : M) (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (he : pfaffianVectorTransform x g h = y) :
    pfaffianVectorTransform y g⁻¹ h⁻¹ = x := by
  rw [←he,pfaffianVectorTransform_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),pfaffianVectorTransform_one]

theorem trace_generic_orbit (x : Fin 50 → F) (z : N → F) (g h : M)
    (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (he : pfaffianVectorTransform (traceSlice z) g h = x) :
    ∃ G H : M, G.det*H.det^2 = 1 ∧
      pfaffianVectorTransform x G H = SectionKernel.pfaffianSection (traceShortA x) (traceShortB x) := by
  let p := sliceB₂ z / 12
  let q := z 2 / 2
  let m := z 4 / 2
  let A := tateShift p q m 1
  let B := tateBasis p q m 1
  have ha : A.det = 1 := by rw [show A = _ from rfl,(tate_shift_det _ _ _ _).1,one_pow]
  have hb : B.det = 1 := by rw [show B = _ from rfl,(tate_shift_det _ _ _ _).2,one_pow]
  have h₁ := trace_inverse_transform _ _ g h hg hh he
  have h₂ := trace_inverse_transform _ _ A B (ha.trans_ne one_ne_zero) (hb.trans_ne one_ne_zero)
    (slice_change z)
  let u := g.det*h.det^2
  have hu : u ≠ 0 := mul_ne_zero hg (pow_ne_zero 2 hh)
  let G := g⁻¹*A⁻¹*sectionSpanFive u
  let H := h⁻¹*B⁻¹*sectionQuadFive u
  have hd : G.det*H.det^2 = 1 := by
    unfold G H
    rw [det_mul,det_mul,det_mul,det_mul,det_nonsing_inv,det_nonsing_inv,
      det_nonsing_inv,det_nonsing_inv,ha,hb,Ring.inverse_eq_inv,Ring.inverse_eq_inv,Ring.inverse_eq_inv,inv_one,mul_one,mul_one,mul_pow,
      mul_mul_mul_comm,section_character_five u hu,inv_pow,←mul_inv]
    exact inv_mul_cancel₀ hu
  have ht : pfaffianVectorTransform x G H =
      SectionKernel.pfaffianSection (u^4*(-sliceC₄ z / 48)) (u^6*(-sliceC₆ z / 864)) := by
    unfold G H
    rw [←pfaffianVectorTransform_mul,←pfaffianVectorTransform_mul,h₁,h₂,section_transform_five u hu]
  obtain ⟨hA,hB⟩ := trace_short_values x _ _ G H hd ht
  exact ⟨G,H,hd,by rw [hA,hB]; exact ht⟩


theorem trace_generic_path (u : F) :
    let L := FractionRing (Polynomial (SliceRing F))
    let ι := algebraMap (Polynomial (SliceRing F)) L
    let x := ι ∘ slicePath u
    ∃ G H : Matrix N N L, G.det*H.det^2 = 1 ∧
      pfaffianVectorTransform x G H = SectionKernel.pfaffianSection (traceShortA x) (traceShortB x) := by
  intro L ι x
  let z := fun k => Polynomial.X * Polynomial.C (traceLiftSlice (sliceDirection u) k)
  let G := slicePerturbation (traceLiftLeft (sliceDirection u))
  let H := slicePerturbation (traceLiftRight (sliceDirection u))
  have hd (a : Matrix N N (Polynomial (SliceRing F))) (ha : a.det ≠ 0) :
      (a.map ι).det ≠ 0 := by
    rw [←RingHom.mapMatrix_apply,←RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr ha
  apply trace_generic_orbit x (ι ∘ z) (G.map ι) (H.map ι)
    (hd G (slice_perturbation_det _)) (hd H (slice_perturbation_det _))
  rw [←pfaffianActionMatrix_field,←show (fun i => ι (traceSlice z i)) = traceSlice (ι ∘ z)
    from trace_slice_map ι z,←pfaffianActionVector_map]
  rfl


omit [CharZero F] in
theorem trace_specialization {L : Type} [Field L] (f : SliceRing F →+* L)
    (hf : Function.Injective f) (x : Fin 50 → F) :
    ∃ (O : ValuationSubring L) (j : SliceRing F →+* O),
      (algebraMap O L).comp j = f ∧
      ∀ P : SliceRing F, eval x P = 0 → j P ∈ IsLocalRing.maximalIdeal O := by
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  let k := (eval x).comp e.symm.toRingHom
  obtain ⟨O,hO,hu⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker k)
    (RingHom.ker_ne_top _)
  let j := f.codRestrict O.toSubring fun p => hO ⟨p,rfl⟩
  refine ⟨O,j,rfl,fun P hP => O.coe_mem_nonunits_iff.mp (hu ?_)⟩
  refine ⟨e P,?_,rfl⟩
  change eval x (e.symm (e P)) = 0
  rw [e.symm_apply_apply,hP]

omit [CharZero F] in
theorem trace_specialization_unit {R : Type} [CommRing R] [IsLocalRing R]
    (x : Fin 50 → F) (j : SliceRing F →+* R)
    (hj : ∀ P : SliceRing F, eval x P = 0 → j P ∈ IsLocalRing.maximalIdeal R)
    (P : SliceRing F) (hp : eval x P ≠ 0) : IsUnit (j P) := by
  have h := hj (1 - P * C (eval x P)⁻¹) (by rw [map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ hp,sub_self])
  rw [map_sub,map_one,map_mul] at h
  exact isUnit_of_mul_isUnit_left (IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ h)

omit [CharZero F] in
theorem trace_specialization_disc {R : Type} [CommRing R] [IsLocalRing R]
    (x : Fin 50 → F) (hx : pfaffianDiscriminant x ≠ 0) (j : SliceRing F →+* R)
    (hj : ∀ P : SliceRing F, eval x P = 0 → j P ∈ IsLocalRing.maximalIdeal R) :
    IsUnit (pfaffianDiscriminant (j ∘ MvPolynomial.X)) := by
  let P := pfaffianDiscriminant (MvPolynomial.X : Fin 50 → SliceRing F)
  have he : eval x P ≠ 0 := by
    rw [show P = _ from rfl,pfaffianDiscriminant_map]
    simpa using hx
  have hu := trace_specialization_unit x j hj P he
  unfold P at hu
  rwa [pfaffianDiscriminant_map] at hu


theorem trace_specialization_short {L : Type} [Field L] [CharZero L] (O : ValuationSubring L)
    (j : SliceRing F →+* O) :
    let x := (algebraMap O L).comp j ∘ MvPolynomial.X
    ∃ a b : O, traceShortA x = a.val ∧ traceShortB x = b.val := by
  intro x
  let y := j ∘ MvPolynomial.X
  let φ := algebraMap O L
  let k := j.comp MvPolynomial.C
  refine ⟨pfaffianInvariantEval (tracePolynomial 4) y * k ((-4085760:F)⁻¹),
    pfaffianInvariantEval (tracePolynomial 6) y * k ((-11346739200:F)⁻¹),?_,?_⟩
  · change _ = φ (_ * _)
    rw [map_mul,pfaffianInvariantEval_map,←RingHom.comp_apply φ k,
      map_inv₀,map_neg,map_ofNat,←div_eq_mul_inv]
    rfl
  · change _ = φ (_ * _)
    rw [map_mul,pfaffianInvariantEval_map,←RingHom.comp_apply φ k,
      map_inv₀,map_neg,map_ofNat,←div_eq_mul_inv]
    rfl


theorem trace_specialization_model (x : Fin 50 → F) (hx : pfaffianDiscriminant x ≠ 0) :
    let L := FractionRing (Polynomial (SliceRing F))
    ∃ (O : ValuationSubring L) (j : SliceRing F →+* O),
      (∀ P : SliceRing F, eval x P = 0 → j P ∈ IsLocalRing.maximalIdeal O) ∧
      IsUnit (pfaffianDiscriminant (j ∘ MvPolynomial.X)) ∧
      ∃ (a b : O) (g h : Matrix N N L), g.det*h.det^2 = 1 ∧
        pfaffianVectorTransform ((algebraMap O L).comp j ∘ MvPolynomial.X) g h =
          SectionKernel.pfaffianSection a.val b.val := by
  intro L
  let ι := algebraMap (Polynomial (SliceRing F)) L
  let u := (5:F)⁻¹
  let f := ι.comp (sliceEval (slicePath u))
  have hf : Function.Injective f := by
    intro a b hab
    apply slice_path_injective u (mul_inv_cancel₀ (by norm_num : (5:F) ≠ 0))
    exact IsFractionRing.injective (Polynomial (SliceRing F)) L hab
  obtain ⟨O,j,he,hj⟩ := trace_specialization f hf x
  obtain ⟨a,b,ha,hb⟩ := trace_specialization_short O j
  obtain ⟨g,h,hχ,hg⟩ := trace_generic_path u
  refine ⟨O,j,hj,trace_specialization_disc x hx j hj,a,b,g,h,hχ,?_⟩
  rw [←ha,←hb,he]
  have he' : f ∘ MvPolynomial.X = ι ∘ slicePath u := by
    funext i
    exact congrArg ι (MvPolynomial.eval₂Hom_X' _ _ _)
  rw [he']
  exact hg

end SelmerRank.HigherRecord
