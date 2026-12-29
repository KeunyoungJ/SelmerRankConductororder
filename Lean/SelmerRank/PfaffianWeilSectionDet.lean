import SelmerRank.PfaffianWedgePolynomial
import SelmerRank.PfaffianWeilTangent

/-! Calibration at the distinguished level-five section. Its augmented
determinant is everywhere nonzero over all characteristic-zero fields.
It must therefore be a unit of the universal polynomial ring over ℚ,
hence constant. This argument uses no invariant-theory input. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank.PfaffianWeilSection
variable {R S : Type} [CommRing R] [CommRing S]

def sectionDet (A B : R) : R :=
  (pfaffianAugment (pfaffianTangentMatrix (SectionKernel.pfaffianSection A B))
    pfaffianSectionDirections).det

theorem sectionDet_map (φ : R →+* S) (A B : R) :
    φ (sectionDet A B) = sectionDet (φ A) (φ B) := by
  unfold sectionDet
  rw [RingHom.map_det]
  change ((pfaffianAugment _ _).map φ).det = _
  rw [pfaffianAugment_map,pfaffianTangentMatrix_map,pfaffianSectionDirections_map,
    pfaffianSection_map]

abbrev P := MvPolynomial (Fin 2) ℚ

def polynomial : P := sectionDet (X 0) (X 1)

theorem polynomial_unit : IsUnit polynomial := by
  by_contra hn
  have hi : Ideal.span {polynomial} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hn
  obtain ⟨I,hI,h⟩ := Ideal.exists_le_maximal _ hi
  let : I.IsMaximal := hI
  let : Field (P ⧸ I) := Ideal.Quotient.field I
  let f : P →+* P ⧸ I := Ideal.Quotient.mk I
  have he : f polynomial = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.subset_span rfl))
  rw [polynomial,sectionDet_map] at he
  have h₃₀ : (30 : P ⧸ I) ≠ 0 := by
    have hx := (f.comp (C : ℚ →+* P)).injective.ne (show (30:ℚ) ≠ 0 by norm_num)
    simpa only [map_ofNat,map_zero] using hx
  exact pfaffianAugment_section_det_ne _ _ h₃₀ he

theorem polynomial_constant : polynomial = C (sectionDet (0:ℚ) 0) := by
  obtain ⟨u,hu⟩ := polynomial_unit
  have hm : polynomial * (↑(u⁻¹) : P) = 1 := hu ▸ u.val_inv
  have hd := totalDegree_mul_of_isDomain polynomial_unit.ne_zero u⁻¹.isUnit.ne_zero
  rw [hm,totalDegree_one] at hd
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show polynomial.totalDegree = 0 by omega)
  have h₀ : eval 0 polynomial = sectionDet (0:ℚ) 0 := by
    rw [polynomial,sectionDet_map,eval_X,eval_X]
    rfl
  rw [hc,eval_C] at h₀
  rw [hc,h₀]

def sectionJacobian : ℚ := sectionDet 0 0 / 5

theorem sectionJacobian_ne : sectionJacobian ≠ 0 :=
  div_ne_zero (pfaffianAugment_section_det_ne _ _ (by norm_num : (30:ℚ) ≠ 0)) (by norm_num)

variable {k : Type} [Field k] [CharZero k]

theorem sectionDet_cast (A B : k) : sectionDet A B = (sectionDet (0:ℚ) 0 : ℚ) := by
  let f : P →+* k := eval₂Hom (Rat.castHom k) ![A,B]
  have h := congrArg f polynomial_constant
  rw [polynomial,sectionDet_map,show f (X 0) = A from eval₂Hom_X' _ _ _,
    show f (X 1) = B from eval₂Hom_X' _ _ _] at h
  exact h.trans (eval₂Hom_C _ _ _)

theorem calibrated (A B : k) :
    (pfaffianAugment (PfaffianWeilTangent.quotientTangent (SectionKernel.pfaffianSection A B))
      pfaffianSectionDirections).det = (sectionJacobian : k) := by
  have h := sectionDet_cast A B
  rw [sectionDet,PfaffianWeilTangent.augment_det] at h
  rw [sectionJacobian,Rat.cast_div,Rat.cast_ofNat,eq_div_iff (by norm_num : (5:k) ≠ 0),mul_comm]
  exact h

end SelmerRank.PfaffianWeilSection
