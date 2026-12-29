import SelmerRank.HigherLowSquare
import SelmerRank.QuarticRootReduction

/-! A pencil element with small first row and column forces the
discriminant into the square of the maximal ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]

theorem det_first_row_square (I J : Ideal R) (hI : I^2 ≤ J) (Q : Matrix (Fin 4) (Fin 4) R)
    (hr : ∀ j, Q 0 j ∈ I) (hc : ∀ i, Q i 0 ∈ I) (hq : Q 0 0 ∈ J) :
    Q.det ∈ J := by
  rw [Matrix.det_apply']
  apply Ideal.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ (0:Fin 4))]
  by_cases h : σ 0 = 0
  · rw [h]
    exact Ideal.mul_mem_right _ _ hq
  have he : σ.symm 0 ∈ Finset.univ.erase 0 :=
    Finset.mem_erase.mpr ⟨fun e => h ((congrArg σ e.symm).trans (Equiv.apply_symm_apply _ _)),Finset.mem_univ _⟩
  rw [←Finset.mul_prod_erase _ _ he,Equiv.apply_symm_apply,←mul_assoc]
  exact Ideal.mul_mem_right _ _ (hI (by rw [pow_two]; exact Ideal.mul_mem_mul (hc _) (hr _)))

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v

theorem low_first_row (Q P : Matrix (Fin 4) (Fin 4) O)
    (hr : ∀ j, Q 0 j ∈ localResidueIdeal v 1) (hc : ∀ i, Q i 0 ∈ localResidueIdeal v 1)
    (hq : Q 0 0 ∈ localResidueIdeal v 2) (hp : P 0 0 ∈ localResidueIdeal v 1) :
    (quadricResolventQuartic Q P).discInvariant ∈ localResidueIdeal v 2 := by
  let f := quadricResolventQuartic Q P
  have h₀ : f.a₀ ∈ localResidueIdeal v 2 := by
    rw [show f = _ from rfl,resolvent_a0]
    apply Ideal.mul_mem_left
    exact det_first_row_square (localResidueIdeal v 1) _ (localResidueIdeal_sq_le v 1) Q hr hc hq
  have h₁ : f.a₁ ∈ localResidueIdeal v 1 := by
    let φ := Ideal.Quotient.mk (localResidueIdeal v 1)
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    change (f.map φ).a₁ = 0
    rw [show f = _ from rfl,quadricResolventQuartic_map]
    exact (resolvent_double_root _ _ (fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (hr j))
      (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)) (Ideal.Quotient.eq_zero_iff_mem.mpr hp)).2
  let φ := Ideal.Quotient.mk (localResidueIdeal v 2)
  rw [←Ideal.Quotient.eq_zero_iff_mem,←BinaryQuartic.map_discInvariant,←BinaryQuartic.reverse_discInvariant]
  apply BinaryQuartic.discInvariant_zero_of_last_square
  · change (φ f.a₁)^2 = 0
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact localResidueIdeal_sq_le v 1 (Ideal.pow_mem_pow h₁ 2)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr h₀

theorem low_row_change (Q P : Matrix (Fin 4) (Fin 4) O) (a b c d : O)
    (hd : IsUnit (a*d-b*c))
    (h : (quadricResolventQuartic (a • Q+b • P) (c • Q+d • P)).discInvariant ∈ localResidueIdeal v 2) :
    (quadricResolventQuartic Q P).discInvariant ∈ localResidueIdeal v 2 := by
  let φ := (LocalIntegers v).subtype
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let g : Matrix (Fin 2) (Fin 2) O := !![a,b;c,d]
  have hg : IsUnit g.det := by rw [show g = _ from rfl,det_fin_two_of]; exact hd
  have he : (quadricResolventQuartic (a • Q+b • P) (c • Q+d • P)).discInvariant =
      g.det^12*(quadricResolventQuartic Q P).discInvariant := by
    apply Subtype.val_injective
    change φ (quadricResolventQuartic (a • Q+b • P) (c • Q+d • P)).discInvariant =
      φ (g.det^12*(quadricResolventQuartic Q P).discInvariant)
    rw [←BinaryQuartic.map_discInvariant,quadricResolventQuartic_map,map_mul,map_pow,
      ←BinaryQuartic.map_discInvariant,quadricResolventQuartic_map]
    have hm : (g.map φ).det = φ g.det := (φ.map_det g).symm
    have h₀ : (g.map φ).det ≠ 0 := by rw [hm]; exact (map_ne_zero_iff φ Subtype.val_injective).mpr hg.ne_zero
    have h₁ := quadricPairTransform_relative_discriminant (Q.map φ) (P.map φ) (g.map φ) 1 h₀
    rw [det_one,mul_one,hm] at h₁
    refine (congrArg BinaryQuartic.discInvariant ?_).trans h₁
    congr 1
    · ext i j
      simp [g,quadricPairTransform,Matrix.add_apply,Matrix.smul_apply]
    · ext i j
      simp [g,quadricPairTransform,Matrix.add_apply,Matrix.smul_apply]
  rw [he] at h
  obtain ⟨u,hu⟩ := hg.pow 12
  rw [←hu] at h
  have h' := Ideal.mul_mem_left (localResidueIdeal v 2) (↑u⁻¹) h
  rw [←mul_assoc,Units.inv_mul,one_mul] at h'
  exact h'

theorem low_short_row (Q P : Matrix (Fin 4) (Fin 4) O)
    (hQ : ∀ j : Fin 4, j.val < 3 → Q 0 j ∈ localResidueIdeal v 1)
    (hP : ∀ j : Fin 4, j.val < 3 → P 0 j ∈ localResidueIdeal v 1)
    (hQs : Q.transpose = Q) (hPs : P.transpose = P)
    (h₀ : Q 0 0 ∈ localResidueIdeal v 2) (h₁ : P 0 0 ∈ localResidueIdeal v 2) :
    (quadricResolventQuartic Q P).discInvariant ∈ localResidueIdeal v 2 := by
  have hc (M : Matrix (Fin 4) (Fin 4) O) (h : M.transpose=M)
      (hr : ∀ j, M 0 j ∈ localResidueIdeal v 1) :
      ∀ i, M i 0 ∈ localResidueIdeal v 1 := fun i => by
        rw [show M i 0 = M 0 i from congrFun (congrFun h 0) i]
        exact hr i
  have he (M : Matrix (Fin 4) (Fin 4) O)
      (hr : ∀ j : Fin 4, j.val < 3 → M 0 j ∈ localResidueIdeal v 1)
      (h : M 0 3 ∈ localResidueIdeal v 1) (j : Fin 4) : M 0 j ∈ localResidueIdeal v 1 := by
    fin_cases j <;> first | exact hr _ (by decide) | exact h
  by_cases h : P 0 3 ∈ localResidueIdeal v 1
  · have hr := he P hP h
    apply low_row_change v Q P 0 1 1 0 (by simp)
    rw [zero_smul,one_smul,one_smul,zero_smul,zero_add,add_zero]
    exact low_first_row v P Q hr (hc P hPs hr) h₁ (hQ 0 (by decide))
  have hu : IsUnit (P 0 3) := by
    rw [localResidueIdeal_one,IsLocalRing.notMem_maximalIdeal] at h
    exact h
  obtain ⟨u,hu⟩ := hu
  let c := -(Q 0 3 * ↑u⁻¹)
  apply low_row_change v Q P 1 c 0 1 (by simp)
  rw [one_smul,zero_smul,one_smul,zero_add]
  have hr : ∀ j, (Q+c • P) 0 j ∈ localResidueIdeal v 1 := by
    apply he
    · intro j hj
      exact Ideal.add_mem _ (hQ _ hj) (Ideal.mul_mem_left _ _ (hP _ hj))
    · rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,←hu,show c = _ from rfl,
        neg_mul,mul_assoc,Units.inv_mul,mul_one,add_neg_cancel]
      exact Ideal.zero_mem _
  exact low_first_row v _ _ hr (hc _ (by rw [transpose_add,transpose_smul,hQs,hPs]) hr)
    (Ideal.add_mem _ h₀ (Ideal.mul_mem_left _ _ h₁)) (hP 0 (by decide))

end SelmerRank.HigherRecord
