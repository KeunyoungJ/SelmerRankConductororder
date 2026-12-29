import SelmerRank.QuarticNormalizedCoefficientIdeals
import SelmerRank.QuarticProjectiveRoots
import SelmerRank.IntegralBoxPacking

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticCoefficientIdeal_common_denominator (q : QuarticAdelicClass K) :
    ∃ d : 𝓞 K,d≠0 ∧
      ∀ (i : Fin 5) (a : K),a∈(quarticCoefficientIdeal q i).val→
        ∃ b : 𝓞 K,(b:K)=(d:K)*a := by
  choose d hd h using fun i : Fin 5=>(quarticCoefficientIdeal q i).val.isFractional
  let D := ∏ i,d i
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun i _=>nonZeroDivisors.ne_zero (hd i)),?_⟩
  intro i a ha
  obtain ⟨b,hb⟩ := h i a ha
  let t := ∏ j ∈ Finset.univ.erase i,d j
  have he : t*d i=D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  refine ⟨t*b,?_⟩
  change algebraMap (𝓞 K) K (t*b)=algebraMap (𝓞 K) K D*a
  rw [map_mul,←he,map_mul,mul_assoc]
  exact congrArg (algebraMap (𝓞 K) K t * ·) hb

theorem BinaryQuartic.projectiveRoots_scaleCoeffs {F : Type} [Field F]
    (f : BinaryQuartic F) (t : F) (ht : t≠0) :
    (f.scaleCoeffs t).projectiveRoots=f.projectiveRoots := by
  ext p
  rw [←p.mk_rep,BinaryQuartic.mem_projectiveRoots_mk,BinaryQuartic.mem_projectiveRoots_mk,
    BinaryQuartic.scaleCoeffs_eval,mul_eq_zero,or_iff_right ht]

def quarticCoefficientBox (q : QuarticAdelicClass K) (B : ℝ) : Set (BinaryQuartic K) :=
  {f | (∀ i,f.coeffs i∈(quarticCoefficientIdeal q i).val) ∧
    ∀ i,‖mixedEmbedding K (f.coeffs i)‖≤B}

theorem quarticCoefficientBox_clear_denominators (q : QuarticAdelicClass K) :
    ∃ (C : ℝ) (d : K),1≤C ∧ d≠0 ∧
      ∀ (B : ℝ),0≤B→∀ f∈quarticCoefficientBox q B,
        ∃ x : Fin 5→𝓞 K, (∀ i,‖integerArchEmbedding K (x i)‖≤C*B) ∧
          (BinaryQuartic.ofCoeffs (fun i=>(x i:K)))=f.scaleCoeffs d := by
  obtain ⟨d,hd,h⟩ := quarticCoefficientIdeal_common_denominator q
  let C := max 1 ‖mixedEmbedding K (d:K)‖
  have hdn : (d:K)≠0 := fun h=>hd (RingOfIntegers.coe_injective h)
  refine ⟨C,d,le_max_left _ _,hdn,?_⟩
  intro B hB f hf
  choose x hx using fun i : Fin 5=>h i (f.coeffs i) (hf.1 i)
  refine ⟨x,?_,?_⟩
  · intro i
    change ‖mixedEmbedding K (x i:K)‖≤_
    rw [hx i,map_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) (hf.2 i) (norm_nonneg _) (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))
  · rw [←BinaryQuartic.ofCoeffs_coeffs (f.scaleCoeffs (d:K))]
    congr 1
    funext i
    rw [BinaryQuartic.scaleCoeffs_coeffs,hx i]

end SelmerRank
