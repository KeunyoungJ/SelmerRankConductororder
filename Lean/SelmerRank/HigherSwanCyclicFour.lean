import SelmerRank.HigherSwanTwoGain

/-! The last jump and the jump of an element of order four satisfy a disjunction of depth bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsLocalRing Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (L : IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)))
    [FiniteDimensional (LocalField v) L]
local notation "B" => localExtensionIntegers v L
local notation "I" => lowerSubgroup v L 0
local notation "M" => Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L))
local notation "τ" => localIntegralMap v L
local notation "F" => LocalField v
local notation "E" => (Nat.card I * Int.toNat (coeffOrder v (2:K)))

theorem swan_cyclic_beta [Normal F L] (π : B) (hπ : π ≠ 0) (hJ : M = Ideal.span {π})
    (σ z : I) (hσ : σ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1)
    (m n : ℕ) (hm : σ.val ∈ localLowerGroup v L m) (hm' : σ.val ∉ localLowerGroup v L (m+1))
    (hn : z.val ∈ localLowerGroup v L n) (h₁ : E+m < n+2*m) (h₂ : n ≤ E) :
    let a := τ z.val π - π
    let b := τ σ.val a - a
    b ∈ M^(E+m+1) ∧ b ∉ M^(E+m+2) := by
  let a := τ z.val π - π
  let b := τ σ.val a - a
  let t := π + τ z.val π
  let y := τ σ.val π - π
  have ha : a ∈ M^(n+1) := (swan_uniformizer_test v L π hJ _ z.property n).mp hn
  have hy : y ∈ M^(m+1) := (swan_uniformizer_test v L π hJ _ σ.property m).mp hm
  have hy' : y ∉ M^(m+2) := mt (swan_uniformizer_test v L π hJ _ σ.property (m+1)).mpr hm'
  obtain ⟨h,h'⟩ := swan_two_depth v L
  have ht : t ∈ M^(n+1) := by
    rw [show t = a+2*π by unfold t a; ring]
    apply Ideal.add_mem _ ha
    have h₀ : π ∈ M := by rw [hJ]; exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.pow_le_pow_right (Nat.succ_le_succ h₂)
      (by rw [pow_succ]; exact Ideal.mul_mem_mul h h₀)
  have ht' : τ z.val t = t := by
    dsimp only [t]
    rw [map_add,←swan_integral_mul,←pow_two,hz]
    exact add_comm _ _
  have hd := swan_gain_two v L π hπ hJ σ z hσ hz hz' m hm _ t ht ht'
  have he : τ σ.val t - t ∈ M^(E+m+2) := Ideal.pow_le_pow_right (by omega) hd
  have hb : b = τ σ.val t - t - 2*y := by
    dsimp only [b,a,t,y]
    rw [map_sub,map_add]
    ring
  have hc : 2*y ∈ M^(E+m+1) := by
    rw [show E+m+1 = E+(m+1) by omega,pow_add]
    exact Ideal.mul_mem_mul h hy
  have hc' : 2*y ∉ M^(E+m+2) := by
    rw [show E+m+2 = E+(m+1)+1 by omega]
    exact swan_depth_product v L _ _ _ _ h h' hy hy'
  change b ∈ M^(E+m+1) ∧ b ∉ M^(E+m+2)
  rw [hb]
  refine ⟨Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) he) hc,fun e => hc' ?_⟩
  rw [show 2*y = τ σ.val t - t - (τ σ.val t - t - 2*y) by ring]
  exact Ideal.sub_mem _ he e


omit [FiniteDimensional (LocalField v) L] in
theorem swan_cyclic_product (σ z : I) (hσ : σ^2 = z) (hz : z^2 = 1)
    (π : B) :
    let a := τ z.val π - π
    let b := τ σ.val a - a
    τ z.val (a*b) = a*b ∧ τ σ.val (a*b) - a*b = -2*a^2 - 4*a*b - b^2 := by
  let a := τ z.val π - π
  let b := τ σ.val a - a
  have ha : τ z.val a = -a := by
    dsimp only [a]
    rw [map_sub,←swan_integral_mul,←pow_two,hz,neg_sub]
    rfl
  have hcomm : z*σ = σ*z := by rw [←hσ,pow_two,mul_assoc]
  have hb : τ z.val b = -b := by
    dsimp only [b]
    rw [map_sub,←swan_integral_mul,hcomm,swan_integral_mul,ha,map_neg]
    ring
  have hc : τ σ.val b = -2*a-b := by
    dsimp only [b]
    rw [map_sub,←swan_integral_mul,←pow_two,hσ,ha]
    ring
  change τ z.val (a*b) = a*b ∧ τ σ.val (a*b) - a*b = _
  rw [map_mul,ha,hb,neg_mul_neg,map_mul,hc]
  exact ⟨rfl,by unfold b; ring⟩

theorem swan_cyclic_bound [Normal F L] (σ z : I) (hσ : σ^2 = z) (hz : z^2 = 1) (hz' : z ≠ 1)
    (m n : ℕ) (hm : σ.val ∈ localLowerGroup v L m) (hm' : σ.val ∉ localLowerGroup v L (m+1))
    (hn : z.val ∈ localLowerGroup v L n) (hn' : z.val ∉ localLowerGroup v L (n+1)) :
    n+m ≤ E ∨ 2*n ≤ E+2*m := by
  have he := swan_involution_bound v L z hz hz' n hn
  by_contra! h
  obtain ⟨π,hπ,hJ⟩ := swan_uniformizer v L
  let a := τ z.val π - π
  let b := τ σ.val a - a
  have ha : a ∈ M^(n+1) := (swan_uniformizer_test v L π hJ _ z.property n).mp hn
  have ha' : a ∉ M^(n+2) := mt (swan_uniformizer_test v L π hJ _ z.property (n+1)).mpr hn'
  obtain ⟨hb,hb'⟩ := swan_cyclic_beta v L π hπ hJ σ z hσ hz hz' m n hm hm' hn (by omega) he
  obtain ⟨h₁,h₂⟩ := swan_cyclic_product v L σ z hσ hz π
  have h₃ : a*b ∈ M^(n+1+(E+m+1)) := by rw [pow_add]; exact Ideal.mul_mem_mul ha hb
  have hd := swan_gain_two v L π hπ hJ σ z hσ hz hz' m hm _ _ h₃ h₁
  rw [h₂] at hd
  have h₄ : 2*a^2 ∈ M^(E+(n+1+(n+1))) := by
    rw [pow_add,pow_add,pow_two]
    exact Ideal.mul_mem_mul (swan_two_depth v L).1 (Ideal.mul_mem_mul ha ha)
  have h₅ : 4*a*b ∈ M^(E+(n+1+(E+m+1))) := by
    rw [show (4:B)*a*b = 2*(2*(a*b)) by ring,pow_add]
    exact Ideal.mul_mem_mul (swan_two_depth v L).1 (Ideal.mul_mem_left _ _ h₃)
  have h₆ : b^2 ∈ M^(E+m+1+(E+m+1)+1) := by
    rw [show b^2 = -(2*a^2) - 4*a*b - (-2*a^2 - 4*a*b - b^2) by ring]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ ((M^_).neg_mem (Ideal.pow_le_pow_right (by omega) h₄))
      (Ideal.pow_le_pow_right (by omega) h₅)) (Ideal.pow_le_pow_right (by omega) hd)
  rw [pow_two] at h₆
  exact swan_depth_product v L _ _ _ _ hb hb' hb hb' h₆

end SelmerRank.HigherRecord
