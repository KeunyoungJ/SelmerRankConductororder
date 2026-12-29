import SelmerRank.LocalPolynomialLift
import SelmerRank.QuarticMattuckMass
import SelmerRank.RepresentationBadCosetProduct

/-! A strong lifting bound for arbitrary systems of integral quadratic
equations, including the singular reduction case. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Matrix MvPolynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) {r : ℕ}

theorem div_residue (d : LocalIntegers v) (hd : d ≠ 0) (b : LocalIntegers v)
    (hb : b ∈ localResidueIdeal v (2*localNatOrder v d+1)) :
    ∃ y ∈ localResidueIdeal v 1, d^2*y = b := by
  have h₂ := pow_ne_zero 2 hd
  have ho : localNatOrder v (d^2) = 2*localNatOrder v d := by
    rw [sq,localNatOrder_mul_of_ne_zero v d d hd hd,two_mul]
  obtain ⟨y,hy⟩ := (localResidueIdeal_order_iff_dvd v _ h₂ b).mp
    (localResidueIdeal_antitone' v (by omega) hb)
  refine ⟨y,?_,hy.symm⟩
  change localValuation v (y:LocalField v) ≤ residueThreshold 1
  rw [hy] at hb
  change localValuation v ((d^2:LocalIntegers v) * y : LocalIntegers v).val ≤ _ at hb
  rw [Subring.coe_mul,map_mul,localNatOrder_val v _ h₂,ho,←residueThreshold_mul] at hb
  exact le_of_mul_le_mul_left hb (by simp [residueThreshold])

def quadraticCorrection (Q : Fin r → Matrix (Fin r) (Fin r) (LocalIntegers v))
    (i : Fin r) : MvPolynomial (Fin r) (LocalIntegers v) :=
  X i + ∑ j, ∑ k, C (Q i j k) * X j * X k

theorem correction_eval (Q : Fin r → Matrix (Fin r) (Fin r) (LocalIntegers v))
    (z : Fin r → LocalIntegers v) (i : Fin r) :
    eval z (quadraticCorrection v Q i) = z i + z ⬝ᵥ (Q i *ᵥ z) := by
  simp [quadraticCorrection,dotProduct,mulVec,Finset.mul_sum,mul_left_comm,mul_comm]

theorem correction_lift (Q : Fin r → Matrix (Fin r) (Fin r) (LocalIntegers v))
    (y : Fin r → LocalIntegers v) (hy : ∀ i, y i ∈ localResidueIdeal v 1) :
    ∃ z : Fin r → LocalIntegers v, (∀ i, z i ∈ localResidueIdeal v 1) ∧
      ∀ i, z i + z ⬝ᵥ (Q i *ᵥ z) = y i := by
  have hjac : (Matrix.of fun i j => eval (IsLocalRing.residue (LocalIntegers v) ∘ (0:Fin r → LocalIntegers v))
      (pderiv j (MvPolynomial.map (IsLocalRing.residue (LocalIntegers v)) (quadraticCorrection v Q i)))) = 1 := by
    ext i j
    simp [quadraticCorrection,pderiv_X,Matrix.one_apply,Pi.single_apply,eq_comm]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    split_ifs <;> simp
  obtain ⟨z,hz,he⟩ := regularPolynomial_local_lift v (quadraticCorrection v Q) 0 y
    (by simpa [quadraticCorrection] using hy) (by rw [hjac,det_one]; exact one_ne_zero)
  exact ⟨z,by simpa using hz,by simpa [correction_eval] using he⟩


theorem quadratic_lift (b : Fin r → LocalIntegers v) (J : Matrix (Fin r) (Fin r) (LocalIntegers v))
    (Q : Fin r → Matrix (Fin r) (Fin r) (LocalIntegers v)) (hd : J.det ≠ 0)
    (hb : ∀ i, b i ∈ localResidueIdeal v (2*localNatOrder v J.det+1)) :
    ∃ w : Fin r → LocalIntegers v, (∀ i, w i ∈ localResidueIdeal v (localNatOrder v J.det+1)) ∧
      ∀ i, b i + (J *ᵥ w) i + w ⬝ᵥ (Q i *ᵥ w) = 0 := by
  choose y hy he using fun i => div_residue v J.det hd (-(b i)) (neg_mem (hb i))
  let B := J.adjugate
  obtain ⟨z,hz,h⟩ := correction_lift v (fun i => B.transpose * Q i * B) y hy
  refine ⟨J.det • (B *ᵥ z),fun i => ?_,fun i => ?_⟩
  · have hzi : (B *ᵥ z) i ∈ localResidueIdeal v 1 :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hz j)
    change localValuation v ((J.det:LocalField v)*((B *ᵥ z) i:LocalField v)) ≤ _
    rw [map_mul,localNatOrder_val v _ hd,←residueThreshold_mul]
    exact mul_le_mul le_rfl hzi zero_le zero_le
  · have hq : z ⬝ᵥ ((B.transpose * Q i * B) *ᵥ z) = (B *ᵥ z) ⬝ᵥ (Q i *ᵥ (B *ᵥ z)) := by
      rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    have hj : J * B = J.det • (1:Matrix (Fin r) (Fin r) (LocalIntegers v)) := mul_adjugate J
    rw [mulVec_smul, mulVec_smul, mulVec_mulVec,hj,smul_mulVec,one_mulVec,
      Pi.smul_apply,Pi.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    have hy' := he i
    rw [←h i,hq] at hy'
    linear_combination hy'

end SelmerRank.HigherRecord
