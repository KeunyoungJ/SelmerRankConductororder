import SelmerRank.DiscriminantResidueMass
import SelmerRank.IntegralVectorResiduePacking

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped NumberField Classical BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

def idealBadResidues (I : NonzeroIntegralIdeal K) :
    Finset (∀ v : idealPrimeSupport I, Fin (n+1)→
      LocalIntegers v.val ⧸ localResidueIdeal v.val (idealPrimeMultiplicity I v.val)) :=
  Fintype.piFinset fun v : idealPrimeSupport I=>D.badResidues v.val (idealPrimeMultiplicity I v.val)

theorem idealBadResidues_card (I : NonzeroIntegralIdeal K) :
    ((D.idealBadResidues I).card:ℝ)=(I.val.absNorm:ℝ)^(n+1)*representationIdealMass D.badMass I := by
  rw [idealBadResidues,Fintype.card_piFinset,Nat.cast_prod]
  simp_rw [D.badResidues_card,pow_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_pow,Finset.univ_eq_attach,
    Finset.prod_attach (idealPrimeSupport I) (fun v=>primeNorm v^idealPrimeMultiplicity I v),
    Finset.prod_attach (idealPrimeSupport I) (fun v=>D.badMass v (idealPrimeMultiplicity I v)),
    ← idealNorm_prod,representationIdealMass]

def integralBadBox (I : NonzeroIntegralIdeal K) (B : ℝ) (hB : 0≤B) : Finset (Fin (n+1)→𝓞 K) :=
  (Fintype.piFinset fun _ : Fin (n+1)=>integralArchBoxFinset B hB).filter fun x=>
    idealVectorResidue I (n+1) x∈D.idealBadResidues I

theorem mem_integralBadBox (I : NonzeroIntegralIdeal K) (B : ℝ) (hB : 0≤B) (x : Fin (n+1)→𝓞 K) :
    x∈D.integralBadBox I B hB ↔ (∀ i,x i∈integralArchBox B) ∧
      ∀ v∈idealPrimeSupport I,(fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))∈
        D.badRegion v (idealPrimeMultiplicity I v) := by
  rw [integralBadBox,Finset.mem_filter,Fintype.mem_piFinset]
  simp only [integralArchBoxFinset_mem]
  apply and_congr_right
  intro _
  rw [idealBadResidues,Fintype.mem_piFinset]
  constructor
  · intro h v hv
    rw [← D.badResidues_preimage]
    exact h ⟨v,hv⟩
  · intro h v
    have hh := h v.val v.property
    rw [← D.badResidues_preimage] at hh
    exact hh

/-- A single integral-ideal divisor test has the actual product Haar
density. Its point bound is uniform for moduli of norm at most B^[K:Q]. -/
theorem integralBadBox_card (I : NonzeroIntegralIdeal K) (B : ℝ) (hB : 0≤B)
    (hI : (I.val.absNorm:ℝ)≤B^(Module.finrank ℚ K)) :
    ((D.integralBadBox I B hB).card:ℝ)≤
      (2*3^(Module.finrank ℚ K):ℝ)^(n+1)*B^(Module.finrank ℚ K*(n+1))*
        representationIdealMass D.badMass I := by
  let S := D.integralBadBox I B hB
  let R := D.idealBadResidues I
  let f := idealVectorResidue I (n+1)
  let c : ℝ := 2*3^(Module.finrank ℚ K)*(B^(Module.finrank ℚ K)/I.val.absNorm)
  have hS : ∀ x∈S,f x∈R := fun x hx=>(Finset.mem_filter.mp hx).2
  have hcard : (S.card:ℝ)=∑ a∈R,(((S.filter fun x=>f x=a).card):ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hS,Nat.cast_sum]
  have hN : (I.val.absNorm:ℝ)≠0 := by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr I.property
  calc
    (S.card:ℝ) = _ := hcard
    _ ≤ ∑ _a∈R,c^(n+1) := by
      apply Finset.sum_le_sum
      intro a ha
      apply integralVectorResidue_packing I (n+1) _ B hB hI
      · intro x hx i
        exact (D.mem_integralBadBox I B hB x).mp (Finset.mem_filter.mp hx).1 |>.1 i
      · intro x hx y hy
        exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    _ = (R.card:ℝ)*c^(n+1) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [show (R.card:ℝ)=(I.val.absNorm:ℝ)^(n+1)*representationIdealMass D.badMass I from D.idealBadResidues_card I]
      dsimp [c]
      rw [mul_pow,div_pow,pow_mul]
      field_simp

end SelmerRank.HomogeneousDiscriminant
