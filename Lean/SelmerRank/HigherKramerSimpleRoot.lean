import SelmerRank.HigherKramerNonroot
import SelmerRank.HigherKramerGood

/-! A tame multiplicative short equation has a simple local
root whose derivative is a unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve MvPolynomial Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v

theorem kramer_simple_root (hv : (6:𝓞 K) ∉ v.asIdeal) (p : A × A)
    (ha : w (p.1:F) = 1) (hf : localForm v p ∈ localResidueIdeal v 1) :
    ∃ r : F, r^3+(p.1:F)*r+(p.2:F) = 0 ∧ w (3*r^2+(p.1:F)) = 1 := by
  have hA : φ p.1 ≠ 0 := (localResidue_nonzero_iff_valuation_one v _).mpr ha
  rw [localForm,localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_add,
    map_mul,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at hf
  let y := 3 * φ p.2 / φ p.1
  have hy : y^3+φ p.1*y+φ p.2 = 0 := by
    unfold y
    field_simp
    linear_combination φ p.2 * hf
  have hd : 3*y^2+φ p.1 ≠ 0 := by
    intro e
    apply mul_ne_zero (tameResidue_three_ne_zero v hv) hA
    unfold y at e
    field_simp at e
    apply mul_left_cancel₀ (pow_ne_zero 2 hA)
    linear_combination hf - e
  obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective (R:=A) y
  let t : Fin 1 → MvPolynomial (Fin 1) A := fun _ => X 0 ^ 3 + C p.1 * X 0 + C p.2
  let q : Fin 1 → A := fun _ => z
  have he : ∀ i, (0:Fin 1 → A) i - eval q (t i) ∈ localResidueIdeal v 1 := by
    intro i
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [t,q,hz]
    linear_combination -hy
  have hj : (Matrix.of fun i j => eval (φ ∘ q) (pderiv j (MvPolynomial.map φ (t i)))).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [t,q,hz]
    exact hd
  obtain ⟨u,hu,h⟩ := regularPolynomial_local_lift v t q 0 he hj
  have h₁ := h 0
  simp [t] at h₁
  have h₂ := hu 0
  rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at h₂
  have h₃ : φ (3*(u 0)^2+p.1) ≠ 0 := by
    rw [map_add,map_mul,map_pow,map_ofNat,h₂,show q 0 = z from rfl,hz]
    exact hd
  refine ⟨u 0,?_,?_⟩
  · simpa using congrArg (A).subtype h₁
  · have h₄ := (localResidue_nonzero_iff_valuation_one v _).mp h₃
    rw [←ValuationSubring.coe_subtype,map_add,map_mul,map_pow,map_ofNat] at h₄
    exact h₄

end SelmerRank.HigherRecord

