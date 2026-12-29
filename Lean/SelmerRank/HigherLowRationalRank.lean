import SelmerRank.HigherLowRank
import SelmerRank.QuadricIntegralLift

/-! A rational low-rank member of the residue pencil has two
independent rows vanishing modulo the maximal ideal after a unit change. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord

theorem rank_map_lower {k E : Type} [Field k] [Field E] (φ : k →+* E) (M : Matrix (Fin 4) (Fin 4) k) :
    M.rank ≤ (M.map φ).rank := by
  obtain ⟨V,U,e,_,_,he⟩ := Matrix.exists_rank_normal_form M
  let r := fun i : Fin M.rank => e.symm (Sum.inl i)
  have h : ((V.map φ * M.map φ * U.map φ).submatrix r r) = 1 := by
    have h' := congrArg (fun A => A.map φ) he
    change φ.mapMatrix _ = _ at h'
    rw [map_mul,map_mul] at h'
    change V.map φ * M.map φ * U.map φ = _ at h'
    rw [h']
    ext i j
    simp [r,Matrix.submatrix_apply,one_apply,apply_ite φ]
  have h₁ := Matrix.rank_submatrix_le (V.map φ * M.map φ * U.map φ) r r
  rw [h,rank_one,Fintype.card_fin] at h₁
  exact h₁.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem residue_rank_rows (Q : Matrix (Fin 4) (Fin 4) O) (h : (Q.map φ).rank ≤ 2) :
    ∃ U : Matrix (Fin 4) (Fin 4) O, IsUnit U.det ∧ ∀ j,
      (U*Q) 0 j ∈ localResidueIdeal v 1 ∧ (U*Q) 1 j ∈ localResidueIdeal v 1 := by
  obtain ⟨V,hV,he⟩ := low_rank_rows _ h
  obtain ⟨U,hU⟩ := QuadricIntegralChart.gl_lift φ (QuadricIntegralLift.residue_unit v)
    IsLocalRing.residue_surjective 4 (GeneralLinearGroup.mk'' V hV)
  have h' : (U.val * Q).map φ = V * Q.map φ := by
    change (φ).mapMatrix (U.val * Q) = _
    rw [map_mul]
    exact congrArg (fun B => B * Q.map φ) (congrArg Units.val hU)
  refine ⟨U.val,(GeneralLinearGroup.det U).isUnit,fun j => ?_⟩
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,←IsLocalRing.residue_eq_zero_iff]
  exact (congrArg (fun B => B 0 j = 0 ∧ B 1 j = 0) h').mpr (he j)

theorem low_rank_integral (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0)
    (Q P : Matrix (Fin 4) (Fin 4) O) (h : (Q.map φ).rank ≤ 2) :
    (quadricResolventQuartic Q P).a₀ ∈ localResidueIdeal v 2 ∧
      (quadricResolventQuartic Q P).a₁ ∈ localResidueIdeal v 1 := by
  obtain ⟨U,hU,hr⟩ := residue_rank_rows v Q h
  have hd : (U*Q).det ∈ localResidueIdeal v 2 := by
    apply localResidueIdeal_sq_le v 1
    rw [←det_transpose,det_apply',pow_two]
    apply Ideal.sum_mem
    intro σ _
    apply Ideal.mul_mem_left
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0:Fin 4)),
      ← Finset.mul_prod_erase _ _ (show (1:Fin 4) ∈ Finset.univ.erase 0 by decide),←mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (hr _).1 (hr _).2)
  rw [det_mul] at hd
  obtain ⟨u,hu⟩ := hU
  rw [←hu] at hd
  have hd' := Ideal.mul_mem_left (localResidueIdeal v 2) (↑u⁻¹) hd
  rw [←mul_assoc,Units.inv_mul,one_mul] at hd'
  refine ⟨by rw [resolvent_a0]; exact Ideal.mul_mem_left _ _ hd',?_⟩
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
  change ((quadricResolventQuartic Q P).map φ).a₁ = 0
  rw [quadricResolventQuartic_map]
  exact (low_rank_double h₂ h₃ _ _ h).2

theorem low_rank_disc (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0)
    (Q P : Matrix (Fin 4) (Fin 4) O) (h : (Q.map φ).rank ≤ 2) :
    (quadricResolventQuartic Q P).discInvariant ∈ localResidueIdeal v 2 := by
  let f := quadricResolventQuartic Q P
  obtain ⟨h₀,h₁⟩ := low_rank_integral v h₂ h₃ Q P h
  let ψ := Ideal.Quotient.mk (localResidueIdeal v 2)
  rw [←Ideal.Quotient.eq_zero_iff_mem,←BinaryQuartic.map_discInvariant,←BinaryQuartic.reverse_discInvariant]
  apply BinaryQuartic.discInvariant_zero_of_last_square
  · change (ψ f.a₁)^2 = 0
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact localResidueIdeal_sq_le v 1 (Ideal.pow_mem_pow h₁ 2)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr h₀

theorem low_rank_rational (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0)
    (Q P : Matrix (Fin 4) (Fin 4) O) (t : k) (h : (t • Q.map φ + P.map φ).rank ≤ 2) :
    (quadricResolventQuartic Q P).discInvariant ∈ localResidueIdeal v 2 := by
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective (R:=O) t
  have he : (u • Q + P).map φ = t • Q.map φ + P.map φ := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,hu]
  apply low_row_change v Q P u 1 1 0 (by simp)
  rw [one_smul,one_smul,zero_smul,add_zero]
  apply low_rank_disc v h₂ h₃
  rw [he]
  exact h

end SelmerRank.HigherRecord
