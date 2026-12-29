import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerDoubleGenerator
import SelmerRank.HigherKramerCompletionCard
import SelmerRank.HigherKramerPairIndex

/-! A nondivisible rational two-torsion point determines the norm
index if the remaining pair is defined over the quadratic field or
the point remains nondivisible there. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerRamifiedPairChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_nonsquare_pair (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0)
    (hD : ∀ z : F, z^2 ≠ -3*r^2-4*W.a₄)
    (hC : ∀ z : F, z^2 ≠ 3*r^2+W.a₄) :
    let a := finiteUnitsMap v d
    quadraticNormDimension a h W = if ∃ t : F, -3*r^2-4*W.a₄ = a.val*t^2 then 0 else 1 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let D := -3*r^2-4*W.a₄
  have hr' : W.toAffine.Nonsingular r 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    simpa [shortRhs] using hr.symm
  change quadraticNormDimension a h W = if ∃ t : F, D = a.val*t^2 then 0 else 1
  by_cases h₁ : ∃ t : F, D = a.val*t^2
  · rw [ite_eq_left h₁]
    obtain ⟨t,ht⟩ := h₁
    have hn : t ≠ 0 := fun e => hD 0 (by change _ = D; rw [ht,e,zero_pow (by decide),mul_zero])
    apply kramer_pair_index v hv a h W r hr hr' t hn ht
    intro P hP
    obtain ⟨u,_,_,hu,_⟩ := kramer_half_root W r hr hr' P hP
    exact hC u hu
  rw [ite_eq_right h₁]
  push Not at h₁
  have hD' (z : L) : z^2 ≠ i D := by
    intro hz
    obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
    have hs : (σ z)^2 = z^2 := by rw [←map_pow,hz,σ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hp
    · obtain ⟨t,ht⟩ := hilbert_fixed_field a h σ hσ z hp
      exact hD t (i.injective (by rw [map_pow,ht,hz]))
    let b := quadraticRoot a h
    have hb : b ≠ 0 := quadraticRoot_ne_zero a h
    have hq : σ (z/b) = z/b := by
      rw [map_div₀,hp,show σ b = -b from quadraticRoot_aut_neg a h σ hσ,neg_div_neg_eq]
    obtain ⟨t,ht⟩ := hilbert_fixed_field a h σ hσ _ hq
    exact h₁ t (i.injective (by rw [map_mul,map_pow,ht,←quadraticRoot_sq a h,
      mul_comm,←mul_pow,div_mul_cancel₀ _ hb,hz]))
  have hV : shortRhs V (i r) = 0 := by
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using congrArg i hr
  have hVL : ∀ z : L, z^2 ≠ -3*(i r)^2-4*V.a₄ := by
    simpa [D,V,WeierstrassCurve.baseChange,map_ofNat] using hD'
  let P := Affine.Point.some r 0 hr'
  apply kramer_double_generator v hv a h W (finiteExtensionPointMap W P)
  · intro Q hQ
    have hr'' : V.toAffine.Nonsingular (i r) 0 := by
      apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero V.Δ'.ne_zero).mp
      rw [Affine.equation_iff]
      simpa [shortRhs] using hV.symm
    have hP' : finiteExtensionPointMap W P = .some (i r) 0 hr'' :=
      (Affine.Point.some.injEq ..).mpr ⟨rfl,map_zero _⟩
    rw [hP'] at hQ
    obtain ⟨u,m,_,hu,hm⟩ := kramer_half_root V _ hV hr'' Q hQ
    have hu' : u^2 = i (3*r^2+W.a₄) := by rw [hu,map_add,map_mul,map_pow,map_ofNat]; rfl
    obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
    have hs : (σ u)^2 = u^2 := by rw [←map_pow,hu',σ.commutes]
    have hs' : σ u = -u := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hp
      · obtain ⟨t,ht⟩ := hilbert_fixed_field a h σ hσ u hp
        exact (hC t (i.injective (by rw [map_pow,ht,hu']))).elim
      exact hp
    obtain ⟨t,ht⟩ := hilbert_fixed_field a h σ hσ (m*σ m) (by
      rw [map_mul,hilbert_involutive a h σ hσ,mul_comm])
    apply hD t
    apply i.injective
    rw [map_pow,ht,mul_pow,←map_pow,hm,map_add,map_mul,map_mul,map_ofNat,map_ofNat,
      σ.commutes,hs',map_sub,map_mul,map_mul,map_neg,map_ofNat,map_pow,map_ofNat]
    change _ = -3*(i r)^2-4*V.a₄
    linear_combination -4*hu
  · exact ⟨P,by rw [ellipticNorm_of_base,quadraticField_finrank]⟩
  · exact (kramer_completion_card v hv d h W).trans (kramer_unique_root_card V V.Δ'.ne_zero _ hV hVL)
  · exact kramer_unique_root_card W W.Δ'.ne_zero r hr hD

end SelmerRank.HigherRecord

