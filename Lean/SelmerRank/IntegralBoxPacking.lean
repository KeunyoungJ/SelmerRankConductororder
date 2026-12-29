import SelmerRank.CuspCoordinatePacking

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module Metric
open scoped Classical NumberField ENNReal Topology BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def integerArchEmbedding (K : Type) [Field K] [NumberField K] : 𝓞 K→+*mixedSpace K :=
  (mixedEmbedding K).comp (algebraMap (𝓞 K) K)

theorem integerArchEmbedding_injective : Function.Injective (integerArchEmbedding K) :=
  (mixedEmbedding_injective K).comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)

def integralArchBox (B : ℝ) : Set (𝓞 K) :=
  {x | ‖integerArchEmbedding K x‖≤B}

theorem integralArchBox_sample_bound (B : ℝ) (hB : 0≤B) (S : Finset (𝓞 K))
    (hS : ∀ x∈S, x∈integralArchBox B) :
    (S.card:ℝ)≤1+(3*B)^(Module.finrank ℚ K) := by
  let T := S.image (algebraMap (𝓞 K) K)
  have hT : ∀ x∈T, x∈(((1:IntegralContent K).val):NFFractionalIdeal K) ∧ ‖mixedEmbedding K x‖≤B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(FractionalIdeal.mem_coeIdeal _).mpr ⟨y,by simp,rfl⟩,hS y hy⟩
  have hh := integralCoordinate_card_bound 1 T B hB hT
  rwa [Finset.card_image_of_injective _ (FaithfulSMul.algebraMap_injective _ _)] at hh

theorem integralArchBox_finite (B : ℝ) (hB : 0≤B) : (integralArchBox (K:=K) B).Finite := by
  by_contra h
  obtain ⟨m,hm⟩ := exists_nat_gt (1+(3*B)^(Module.finrank ℚ K):ℝ)
  obtain ⟨S,hS,hcard⟩ := Set.Infinite.exists_subset_card_eq h m
  have hh := integralArchBox_sample_bound B hB S hS
  rw [hcard] at hh
  exact (not_lt_of_ge hh) hm

def integralArchBoxFinset (B : ℝ) (hB : 0≤B) : Finset (𝓞 K) :=
  (integralArchBox_finite B hB).toFinset

theorem integralArchBoxFinset_mem (B : ℝ) (hB : 0≤B) (x : 𝓞 K) :
    x∈integralArchBoxFinset B hB ↔ x∈integralArchBox B :=
  Set.Finite.mem_toFinset _

theorem integralArchBoxFinset_card (B : ℝ) (hB : 0≤B) :
    ((integralArchBoxFinset (K:=K) B hB).card:ℝ)≤1+(3*B)^(Module.finrank ℚ K) :=
  integralArchBox_sample_bound B hB _ (fun x hx=>(integralArchBoxFinset_mem B hB x).mp hx)

theorem integralArchBoxFinset_nonempty (B : ℝ) (hB : 0≤B) :
    (integralArchBoxFinset (K:=K) B hB).Nonempty :=
  ⟨0,(integralArchBoxFinset_mem B hB 0).mpr (by change ‖integerArchEmbedding K 0‖≤B; rw [map_zero,norm_zero]; exact hB)⟩

/-- Uniform packing in any residue class of a prime ideal, including
moduli larger than the archimedean box. -/
theorem integralPrimeResidue_packing (v : FinitePrime K) (S : Finset (𝓞 K)) (B : ℝ)
    (hB : 0≤B) (hS : ∀ x∈S, x∈integralArchBox B)
    (hres : ∀ x∈S, ∀ y∈S, x-y∈v.asIdeal) :
    (S.card:ℝ)≤(3:ℝ)^(Module.finrank ℚ K)*(B^(Module.finrank ℚ K)/primeNorm v+1) := by
  let d := primeNorm v^(1/(Module.finrank ℚ K:ℝ))
  let T := S.image (integerArchEmbedding K)
  have hd : 0<d := Real.rpow_pos_of_pos (primeNorm_pos v) _
  have hbox : ∀ x∈T,‖x‖≤max B d := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (hS y hy).trans (le_max_left _ _)
  have hsep : ∀ x∈T,∀ y∈T,x≠y→d≤‖x-y‖ := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [← map_sub]
    exact primeIntegral_norm_lower v (algebraMap (𝓞 K) K (a-b))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a-b,hres a ha b hb,rfl⟩)
      (fun h=>hxy (congrArg (integerArchEmbedding K) (sub_eq_zero.mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) K (h.trans (map_zero _).symm)))))
  have hh := normPacking_bound T (max B d) d hd (le_max_right _ _) hbox hsep
  rw [Finset.card_image_of_injective _ integerArchEmbedding_injective,mixedEmbedding.finrank,div_pow,mul_pow] at hh
  have hpow : d^(Module.finrank ℚ K)=primeNorm v := by
    unfold d
    rw [← Real.rpow_mul_natCast (primeNorm_pos v).le,
      show (1/(Module.finrank ℚ K:ℝ))*Module.finrank ℚ K=1 by
        field_simp [show (Module.finrank ℚ K:ℝ)≠0 by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'],
      Real.rpow_one]
  rw [hpow] at hh
  refine hh.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hb : B≤d
  · rw [max_eq_right hb,hpow,div_self (primeNorm_pos v).ne']
    exact le_add_of_nonneg_left (div_nonneg (pow_nonneg hB _) (primeNorm_pos v).le)
  · rw [max_eq_left (le_of_not_ge hb)]
    exact le_add_of_nonneg_right zero_le_one

end SelmerRank
