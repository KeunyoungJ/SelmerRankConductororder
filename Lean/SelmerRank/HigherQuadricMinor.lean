import SelmerRank.HigherMinorOrders
import SelmerRank.QuadricRelativeInvariant

/-! A quantitative Jacobian criterion for a pair of integral
quadrics through the first coordinate vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quadric_shear (Q P : Matrix (Fin 4) (Fin 4) (LocalIntegers v)) (c : LocalIntegers v) :
    (quadricResolventQuartic (Q-c • P) P).discInvariant =
      (quadricResolventQuartic Q P).discInvariant := by
  apply (show Function.Injective (LocalIntegers v).subtype from Subtype.val_injective)
  rw [←BinaryQuartic.map_discInvariant,←BinaryQuartic.map_discInvariant,
    quadricResolventQuartic_map,quadricResolventQuartic_map]
  let φ := (LocalIntegers v).subtype
  let g : Matrix (Fin 2) (Fin 2) (LocalField v) := !![1,-φ c;0,1]
  have hg : g.det = 1 := by simp [g,det_fin_two]
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have h := quadricPairTransform_relative_discriminant (Q.map φ) (P.map φ) g 1 (by rw [hg]; exact one_ne_zero)
  rw [hg,det_one,mul_one,one_pow,one_mul] at h
  have he : (Q-c • P).map φ = Q.map φ - φ c • P.map φ := by
    ext i j
    simp [Matrix.map_apply,smul_eq_mul]
  rw [he]
  simpa [quadricPairTransform,g,sub_eq_add_neg,φ] using h

theorem quadric_swap (Q P : Matrix (Fin 4) (Fin 4) (LocalIntegers v)) :
    (quadricResolventQuartic P Q).discInvariant =
      (quadricResolventQuartic Q P).discInvariant := by
  apply (show Function.Injective (LocalIntegers v).subtype from Subtype.val_injective)
  rw [←BinaryQuartic.map_discInvariant,←BinaryQuartic.map_discInvariant,
    quadricResolventQuartic_map,quadricResolventQuartic_map]
  let φ := (LocalIntegers v).subtype
  let g : Matrix (Fin 2) (Fin 2) (LocalField v) := !![0,1;1,0]
  have hg : g.det = -1 := by simp [g,det_fin_two]
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have h := quadricPairTransform_relative_discriminant (Q.map φ) (P.map φ) g 1 (by rw [hg]; exact neg_ne_zero.mpr one_ne_zero)
  rw [hg,det_one,mul_one,show (-1:LocalField v)^12 = 1 by ring,one_mul] at h
  simpa [quadricPairTransform,g,φ] using h

theorem quadric_minor (Q P : Matrix (Fin 4) (Fin 4) (LocalIntegers v))
    (hQ : Q.transpose = Q) (hP : P.transpose = P) (hq : Q 0 0 = 0) (hp : P 0 0 = 0)
    (hd : (quadricResolventQuartic Q P).discInvariant ≠ 0) :
    ∃ i j, Q i 0 * P j 0 - Q j 0 * P i 0 ∉
      localResidueIdeal v (2*localNatOrder v (quadricResolventQuartic Q P).discInvariant+1) := by
  let ν := localNatOrder v (quadricResolventQuartic Q P).discInvariant
  by_contra! h
  obtain ⟨c,hc|hc⟩ := quadric_order v (fun i => Q i 0) (fun i => P i 0) ν h
  · have he := quadric_minor_certificate (localResidueIdeal v (ν+1)) (P-c • Q) Q
      (fun j => by rw [←hP,←hQ]; exact hc j) hc (hq ▸ zero_mem _)
    rw [quadric_shear,quadric_swap] at he
    exact Nat.not_succ_le_self ν ((order_iff v _ hd _).mp he)
  · have he := quadric_minor_certificate (localResidueIdeal v (ν+1)) (Q-c • P) P
      (fun j => by rw [←hP,←hQ]; exact hc j) hc (hp ▸ zero_mem _)
    rw [quadric_shear] at he
    exact Nat.not_succ_le_self ν ((order_iff v _ hd _).mp he)

end SelmerRank.HigherRecord
