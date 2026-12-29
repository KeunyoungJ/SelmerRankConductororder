import SelmerRank.HigherPfaffianNodeSpecialization
import SelmerRank.HigherFiveRank
import SelmerRank.QuarticMattuckMass

/-! At order one the adjugate survives reduction. A nonzero column gives a rational point of the quadratic kernel. -/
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

theorem node_column_nonzero (x : Fin 50 → F) (h : (pfaffianDiscriminantMatrix x).adjugate ≠ 0) :
    ∃ (k : Fin 15) (r : N), nodeColumn x k r ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  let p := pfaffianQuadraticMonomial i
  have he : nodeIndex p.1 p.2 = i := by
    have hw : ∀ a b : Fin 15, pfaffianQuadraticMonomial a = pfaffianQuadraticMonomial b ∨
        pfaffianQuadraticMonomial a = (pfaffianQuadraticMonomial b).swap → a = b := by decide
    exact hw _ _ (quadratic_find p.1 p.2).choose_spec
  refine ⟨k,p.2,fun hz => hk ?_⟩
  have h' := congrFun hz p.1
  rw [nodeColumn,he] at h'
  exact h'

theorem node_residue_kernel (x : Fin 50 → F) (h : (pfaffianDiscriminantMatrix x).adjugate ≠ 0)
    (hx : pfaffianDiscriminant x = 0) (h₂ : (2:F) ≠ 0) :
    ∃ u : N → F, u ≠ 0 ∧ pfaffianDiscriminantMatrix x *ᵥ quadraticVec u = 0 := by
  obtain ⟨k,r,hr⟩ := node_column_nonzero x h
  have he := node_expression_zero x hx h₂ 1 1 k r
  rw [node_expression_field,pfaffianVectorTransform_one,adjugate_one,one_mulVec] at he
  exact ⟨_,hr,he⟩

theorem node_adjugate_dvd {R : Type} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 15) (Fin 15) R) (h : A.det ≠ 0)
    (hd : ∀ i j, A.det ∣ A.adjugate i j) : IsUnit A.det := by
  choose b hb using hd
  let B := Matrix.of b
  have he : A.adjugate = A.det • B := by
    ext i j
    exact hb i j
  have ha := mul_adjugate A
  rw [he,Matrix.mul_smul] at ha
  have hi : A * B = 1 := by
    ext i j
    exact mul_left_cancel₀ h (congrFun (congrFun ha i) j)
  exact isUnit_of_dvd_one ⟨B.det,by rw [←det_mul,hi,det_one]⟩


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem node_adjugate_residue (A : Matrix (Fin 15) (Fin 15) O)
    (h : A.det ≠ 0) (ho : localNatOrder v A.det = 1) :
    (A.map φ).adjugate ≠ 0 := by
  intro hz
  have he : A.adjugate.map φ = 0 := (φ).map_adjugate A |>.trans hz
  have hu := node_adjugate_dvd A h (by
    intro i j
    rw [← localResidueIdeal_order_iff_dvd v _ h,ho,localResidueIdeal_one,
      ← IsLocalRing.residue_eq_zero_iff]
    exact congrFun (congrFun he i) j)
  have hm : A.det ∈ IsLocalRing.maximalIdeal O := by
    rw [←localResidueIdeal_one,localResidueIdeal_iff,ho]
    exact Or.inr le_rfl
  exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hm

theorem node_point_residue (x : Fin 50 → O)
    (h : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) = 1)
    (h₂ : (2:k) ≠ 0) :
    ∃ u : N → k, u ≠ 0 ∧ pfaffianDiscriminantMatrix (φ ∘ x) *ᵥ quadraticVec u = 0 := by
  apply node_residue_kernel _ _ _ h₂
  · rw [show φ ∘ x = fun i => φ (x i) from rfl, pfaffianDiscriminantMatrix_map]
    exact node_adjugate_residue v _ h ho
  · rw [show φ ∘ x = fun i => φ (x i) from rfl, ←pfaffianDiscriminant_map,
      IsLocalRing.residue_eq_zero_iff,← localResidueIdeal_one, localResidueIdeal_iff,ho]
    exact Or.inr le_rfl

end SelmerRank.HigherRecord
