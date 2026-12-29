import SelmerRank.HigherKramerOddTwistCard
import SelmerRank.HigherKramerTwistDimension

/-! The norm images of a short curve and its twist have equal
indices over an odd local field. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerOddTwistIndexChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_twist_index (hv : (2:LocalResidue v) ≠ 0)
    (d : Fˣ) (h : ∀ z : F, z^2 ≠ d.val) (x y : F)
    (hd : (localShort x y).Δ ≠ 0) (ht : (localShortTwist x y d).Δ ≠ 0) :
    quadraticNormDimension d h (localShort x y) = quadraticNormDimension d h (localShortTwist x y d) := by
  let W := localShort x y
  let V := localShortTwist x y d
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  let L := QuadraticField d h
  let e := kramerTwistPoint d h x y
  obtain ⟨s,hs⟩ := hilbert_nontrivial_aut d h
  let i := finiteExtensionPointMap («L»:=L) W
  let j := finiteExtensionPointMap («L»:=L) V
  let g := finiteExtensionGaloisMap W s
  let n := (ellipticNorm W).comp e.toAddMonoidHom
  let m := ellipticNorm («L»:=L) V
  let U := (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range
  let T := (nsmulAddMonoidHom (α:=V.toAffine.Point) 2).range
  have ha := kramer_twist_anti d h x y s hs
  have hs' (σ : L ≃ₐ[F] L) : σ = 1 ∨ σ = s := by
    by_cases hσ : σ = 1
    · exact Or.inl hσ
    exact Or.inr (AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext
      ((quadraticRoot_aut_neg d h σ hσ).trans (quadraticRoot_aut_neg d h s hs).symm)))
  have hfix (A : W.toAffine.Point) : g (i A) = i A :=
    (finiteExtensionPointMap_fixed W _).mp ⟨A,rfl⟩ s
  have hanti (B : V.toAffine.Point) : g (e (j B)) = -e (j B) := by
    rw [show g (e (j B)) = -(e (finiteExtensionGaloisMap V s (j B))) from ha _,
      (finiteExtensionPointMap_fixed V _).mp ⟨B,rfl⟩ s]
  have h₁ (P : (V⁄L).toAffine.Point) : i (n P) = e P + g (e P) := by
    change finiteExtensionPointMap W (ellipticNorm W (e P)) = _
    rw [ellipticNorm_map,quadratic_trace_pair W s hs (quadraticField_finrank d h)]
  have h₂ (P : (V⁄L).toAffine.Point) : e (j (m P)) = e P - g (e P) := by
    change e (finiteExtensionPointMap V (ellipticNorm V P)) = _
    rw [ellipticNorm_map,quadratic_trace_pair V s hs (quadraticField_finrank d h),map_add]
    exact congrArg (e P + ·) (neg_eq_iff_eq_neg.mpr (ha P)).symm
  have he : U.comap n = T.comap m := by
    ext P
    constructor
    · rintro ⟨A,hA⟩
      change 2 • A = n P at hA
      have hh := h₁ P
      rw [←hA,map_nsmul,two_nsmul] at hh
      let Q : antiFixedPoints g := ⟨e P - i A,by
        change g (e P - i A) = -(e P - i A)
        rw [map_sub,hfix,show g (e P) = i A+i A-e P by rw [hh]; abel]
        abel⟩
      obtain ⟨B,hB⟩ := (antiPointEquiv W V s hs' e ha).surjective Q
      have hB' : e (j B) = e P-i A := congrArg Subtype.val hB
      refine ⟨B,finiteExtensionPointMap_injective («L»:=L) V (e.injective ?_)⟩
      change e (j (2 • B)) = e (j (m P))
      rw [map_nsmul,map_nsmul,hB',h₂,two_nsmul,show g (e P) = i A+i A-e P by rw [hh]; abel]
      abel
    · rintro ⟨B,hB⟩
      change 2 • B = m P at hB
      have hh := h₂ P
      rw [←hB,map_nsmul,map_nsmul,two_nsmul] at hh
      have hf : g (e P-e (j B)) = e P-e (j B) := by
        rw [map_sub,hanti,show g (e P) = e P-(e (j B)+e (j B)) by rw [hh]; abel]
        abel
      obtain ⟨A,hA⟩ := (fixedPointEquiv W s hs').surjective ⟨_,hf⟩
      have hA' : i A = e P-e (j B) := congrArg Subtype.val hA
      refine ⟨A,finiteExtensionPointMap_injective («L»:=L) W ?_⟩
      change i (2 • A) = i (n P)
      rw [map_nsmul,hA',h₁,two_nsmul,show g (e P) = e P-(e (j B)+e (j B)) by rw [hh]; abel]
      abel
  have hn : n.range = (ellipticNorm («L»:=L) W).range := by
    ext z
    constructor
    · rintro ⟨P,rfl⟩
      exact ⟨e P,rfl⟩
    · rintro ⟨P,rfl⟩
      exact ⟨e.symm P,by change ellipticNorm W (e (e.symm P)) = _; rw [AddEquiv.apply_symm_apply]⟩
  have hU : U ≤ n.range := by
    rw [hn]
    rintro _ ⟨P,rfl⟩
    exact ⟨i P,by rw [ellipticNorm_of_base,quadraticField_finrank]; rfl⟩
  have hT : T ≤ m.range := by
    rintro _ ⟨P,rfl⟩
    exact ⟨j P,by rw [ellipticNorm_of_base,quadraticField_finrank]; rfl⟩
  have hi : U.relIndex n.range = T.relIndex m.range := by
    rw [←AddSubgroup.index_comap,←AddSubgroup.index_comap,he]
  have he' : U.index = T.index := by
    rw [AddSubgroup.index_eq_card,AddSubgroup.index_eq_card]
    exact kramer_odd_division_card v hv x y d hd ht
  rw [←AddSubgroup.relIndex_mul_index hU,←AddSubgroup.relIndex_mul_index hT,hi] at he'
  have hn' : T.relIndex m.range ≠ 0 := by
    have hcard := (mattuck_division_card v (mattuck_direct K) W 2 (by decide)).1
    have hz : U.index ≠ 0 := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne'
    rw [←AddSubgroup.relIndex_mul_index hU,hi] at hz
    exact left_ne_zero_of_mul hz
  have hr := mul_left_cancel₀ hn' he'
  rw [hn,AddSubgroup.index_eq_card,AddSubgroup.index_eq_card] at hr
  apply (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective
  change 2 ^ quadraticNormDimension d h W = 2 ^ quadraticNormDimension d h V
  rw [←kramer_finite_card v d h _ hd,←kramer_finite_card v d h _ ht]
  exact hr

end SelmerRank.HigherRecord
