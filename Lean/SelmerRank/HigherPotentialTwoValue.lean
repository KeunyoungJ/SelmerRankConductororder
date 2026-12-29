import SelmerRank.HigherPotentialTwoRoot

/-! The vertical coordinate at the unit flex yields a square root of
the splitting parameter up to a perturbation divisible by four. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "w" => localValuation v
local notation "L" => localDivisionField v W
local notation "I" => lowerSubgroup v L 0
local notation "B" => localExtensionIntegers v L
local notation "f" => algebraMap (LocalField v) (localDivisionField v W)
attribute [local instance] swanDecidable

theorem potential_two_y (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (C : VariableChange F) (d t q : F)
    (he : C • W = ⟨0,d/4,0,-36*d^2*t,-d^3*t⟩)
    (hq : 3*q^4+q^3-216*t*q^2-12*t*q-t-1296*t^2 = 0) :
    ∃ y : L, y^2 = (f d*f q)^3 + f d/4*(f d*f q)^2 - 36*(f d)^2*f t*(f d*f q) - (f d)^3*f t ∧
      ∀ z : I, z^2 = 1 → z ≠ 1 → z.val y = -y := by
  have hr : ((C • W)⁄L).Ψ₃.eval (f d*f q) = 0 := by
    rw [he,baseChange,map_Ψ₃,←map_mul,eval_map,eval₂_at_apply,
      potential_two_quartic v d t q hq,map_zero]
  obtain ⟨y,h,hy⟩ := potential_two_flex v W hv hW C _ hr
  refine ⟨y,?_,?_⟩
  · have h₁ := h.1
    rw [he,Affine.equation_iff] at h₁
    simp only [baseChange,toAffine,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_mul,map_div₀,
      map_pow,map_neg,map_zero,map_ofNat,zero_mul,add_zero] at h₁
    linear_combination h₁
  · intro z hz hz'
    have hy' : 3 • (Affine.Point.some (f d*f q) y h : ((C • W)⁄L).toAffine.Point) = 0 := by
      convert hy using 1
      congr 9
      all_goals exact Subsingleton.elim _ _
    have hz₁ := swan_flex_negated v W hv hW C z hz hz' _ hy'
    rw [Affine.Point.map_some,Affine.Point.neg_some,Affine.Point.some.injEq] at hz₁
    have h₁ := hz₁.2
    rw [he,Affine.negY] at h₁
    simpa [baseChange,toAffine] using h₁


theorem potential_two_lift (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (h : 1 < w (W.c₄^3/W.Δ)) (D u : F) (hu : u ≠ 0) (he : -W.c₆/W.c₄ = u^2*D) :
    ∃ (s : L) (c : A), s^2 = f D * (1+4*f c) ∧
      ∀ z : I, z^2 = 1 → z ≠ 1 → z.val s = -s := by
  obtain ⟨d,t,C,hd,hd',ht,_,hC⟩ := potential_three_model v W hW h
  obtain ⟨q,hq,hq'⟩ := potential_two_root v hv t ht
  obtain ⟨y,hy,hy'⟩ := potential_two_y v W hv hW C d t q hC hq'
  obtain ⟨a,ha⟩ := (adicCompletionIntegers.integers K v).exists_of_le_one (r:=t) ht.le
  have hq₀ : (q:F) ≠ 0 := (hq.map (algebraMap A F)).ne_zero
  obtain ⟨Q,hQ⟩ := hq
  let c : A := q-36*a*(Q⁻¹).val-a*(Q⁻¹).val^2
  let g := algebraMap A F
  have hg : g a = t := ha
  have hq₁ : g (Q⁻¹).val = (g q)⁻¹ := by
    rw [←hQ]
    apply eq_inv_of_mul_eq_one_left
    rw [←map_mul,Units.inv_mul,map_one]
  have hc : g c = g q-36*t/g q-t/(g q)^2 := by
    unfold c
    rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_pow,hg,hq₁,map_ofNat,
      div_eq_mul_inv,div_eq_mul_inv,inv_pow]
  let s := 2*y/(f d*f (g q))/f u
  refine ⟨s,c,?_,?_⟩
  · let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    have hv' : (2*y/(f d*f (q:F)))^2 =
        f d*(1+4*(f (q:F)-36*f t/f (q:F)-f t/(f (q:F))^2)) := by
      have hqL : f (q:F) ≠ 0 := by simpa only [map_zero] using (algebraMap F L).injective.ne hq₀
      change y^2 = (f d*f (q:F))^3 + f d/4*(f d*f (q:F))^2 - 36*f d^2*f t*(f d*f (q:F)) - f d^3*f t at hy
      rw [div_pow,mul_pow,hy]
      field_simp
      ring
    unfold s
    change (2*y/(f d*f (q:F))/f u)^2 = _
    rw [div_pow,hv',show f (c:F) = f (g c) from rfl,hc,
      map_sub,map_sub,map_div₀,map_mul,map_ofNat,map_div₀,map_pow,hd,he,map_mul,map_pow]
    have hu₁ : f u ≠ 0 := by simpa only [map_zero] using (algebraMap F L).injective.ne hu
    field_simp
    rfl
  · intro z hz hz'
    dsimp only [s]
    rw [map_div₀,map_div₀,map_mul,map_mul,map_ofNat,hy' z hz hz',AlgEquiv.commutes,
      AlgEquiv.commutes,AlgEquiv.commutes]
    ring

end SelmerRank.HigherRecord
