import SelmerRank.HigherKramerLocal
import SelmerRank.HigherKramerNorm
import SelmerRank.QuadraticTwistIsogeny

/-! The point isomorphism over the local quadratic field
anticommutes with the nonidentity automorphism. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [CharZero K] (d : Kˣ) (h : ∀ r : K, r^2 ≠ (d:K))
local notation "L" => QuadraticField d h
variable (x₀ y₀ : K)
omit [CharZero K] in
theorem kramer_twist_change :
    quadraticTwistChange d h • ((localShort x₀ y₀)⁄L) = (localShortTwist x₀ y₀ d)⁄L := by
  have hr := quadraticRoot_sq d h
  ext
  all_goals simp [quadraticTwistChange,localShort,localShortTwist,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  · rw [show quadraticRoot d h ^ 4 = (quadraticRoot d h ^ 2)^2 by ring,hr]
    exact Or.inl rfl
  · rw [show quadraticRoot d h ^ 6 = (quadraticRoot d h ^ 2)^3 by ring,hr]
    exact Or.inl rfl

variable [(localShort x₀ y₀).IsElliptic]

def kramerTwistPoint :
    ((localShortTwist x₀ y₀ d)⁄L).toAffine.Point ≃+ ((localShort x₀ y₀)⁄L).toAffine.Point := by
  let : ((localShort x₀ y₀)⁄L).IsElliptic := by
    change ((localShort x₀ y₀).map (algebraMap K L)).IsElliptic
    infer_instance
  exact (Affine.Point.equivOfEq (kramer_twist_change d h x₀ y₀).symm).trans
    (Affine.Point.equivVariableChange ((localShort x₀ y₀)⁄L) (quadraticTwistChange d h))

omit [CharZero K] in
theorem kramer_twist_point_some {x y : L} (hn : ((localShortTwist x₀ y₀ d)⁄L).toAffine.Nonsingular x y) :
    ∃ hn' : ((localShort x₀ y₀)⁄L).toAffine.Nonsingular ((quadraticRoot d h)⁻¹^2*x) ((quadraticRoot d h)⁻¹^3*y),
      kramerTwistPoint d h x₀ y₀ (.some x y hn) = .some _ _ hn' := by
  let W := (localShort x₀ y₀)⁄L
  let C := quadraticTwistChange d h
  let : W.IsElliptic := by
    change ((localShort x₀ y₀).map (algebraMap K L)).IsElliptic
    infer_instance
  have h₀ : (C • W).toAffine.Nonsingular x y := (kramer_twist_change d h x₀ y₀).symm ▸ hn
  have hh := Affine.equation_iff_nonsingular.mp
    ((Affine.variableChange_equation W.toAffine C x y).mpr (Affine.equation_iff_nonsingular.mpr h₀))
  have h₁ : W.toAffine.Nonsingular ((quadraticRoot d h)⁻¹^2*x) ((quadraticRoot d h)⁻¹^3*y) := by
    simpa [C,quadraticTwistChange] using hh
  refine ⟨h₁,?_⟩
  unfold kramerTwistPoint
  erw [AddEquiv.trans_apply,Affine.Point.equivOfEq_some,Affine.Point.equivVariableChange_some,Affine.Point.some.injEq]
  simp [quadraticTwistChange]

omit [CharZero K] in
theorem kramer_twist_anti (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
    (P : ((localShortTwist x₀ y₀ d)⁄L).toAffine.Point) :
    finiteExtensionGaloisMap (localShort x₀ y₀) σ (kramerTwistPoint d h x₀ y₀ P) =
      -(kramerTwistPoint d h x₀ y₀ (finiteExtensionGaloisMap (localShortTwist x₀ y₀ d) σ P)) := by
  cases P with
  | zero => change finiteExtensionGaloisMap (localShort x₀ y₀) σ (kramerTwistPoint d h x₀ y₀ 0) = -(kramerTwistPoint d h x₀ y₀ (finiteExtensionGaloisMap (localShortTwist x₀ y₀ d) σ 0)); simp only [map_zero,neg_zero]
  | some x y hx =>
    obtain ⟨hn,he⟩ := kramer_twist_point_some d h x₀ y₀ hx
    rw [he]
    change Affine.Point.some (σ ((quadraticRoot d h)⁻¹^2*x)) (σ ((quadraticRoot d h)⁻¹^3*y)) _ =
      -(kramerTwistPoint d h x₀ y₀ (.some (σ x) (σ y) _))
    obtain ⟨_,hf⟩ := kramer_twist_point_some d h x₀ y₀ (by
      exact (Affine.baseChange_nonsingular (localShortTwist x₀ y₀ d).toAffine σ.toAlgHom.injective x y).mpr hx)
    change Affine.Point.some (σ.toAlgHom ((quadraticRoot d h)⁻¹^2*x)) (σ.toAlgHom ((quadraticRoot d h)⁻¹^3*y)) _ =
      -(kramerTwistPoint d h x₀ y₀ (.some (σ.toAlgHom x) (σ.toAlgHom y) _))
    rw [hf,Affine.Point.neg_some,Affine.Point.some.injEq]
    simp [map_mul,map_pow,map_inv₀,quadraticRoot_aut_neg d h σ hσ,Affine.negY,localShort]
    try ring

theorem kramer_twist_double (s : L ≃ₐ[K] L) (hs : s ≠ 1)
    (H : ∀ P : ((localShort x₀ y₀)⁄L).toAffine.Point,
      ∃ A, ellipticNorm (localShort x₀ y₀) P = 2 • A)
    (P : ((localShortTwist x₀ y₀ d)⁄L).toAffine.Point) :
    ∃ B, ellipticNorm (localShortTwist x₀ y₀ d) P = 2 • B := by
  let W := localShort x₀ y₀
  let V := localShortTwist x₀ y₀ d
  let e := kramerTwistPoint d h x₀ y₀
  let i := finiteExtensionPointMap («L»:=L) W
  let j := finiteExtensionPointMap («L»:=L) V
  let g := finiteExtensionGaloisMap W s
  have ha := kramer_twist_anti d h x₀ y₀ s hs
  have ht (σ : L ≃ₐ[K] L) : σ = 1 ∨ σ = s := by
    by_cases hσ : σ = 1
    · exact Or.inl hσ
    exact Or.inr (AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext
      ((quadraticRoot_aut_neg d h σ hσ).trans (quadraticRoot_aut_neg d h s hs).symm)))
  obtain ⟨A,hA⟩ := H (e P)
  have h₁ : e P + g (e P) = 2 • i A := by
    rw [←map_nsmul,←hA,ellipticNorm_map,quadratic_trace_pair W s hs (quadraticField_finrank d h)]
  have h₂ : g (i A) = i A :=
    (finiteExtensionPointMap_fixed W _).mp ⟨A,rfl⟩ s
  let Q : antiFixedPoints g := ⟨e P - i A,by
    change g (e P - i A) = -(e P - i A)
    rw [map_sub,h₂]
    rw [two_nsmul] at h₁
    have he := congrArg (fun x => x-e P-i A) h₁
    calc
      g (e P)-i A = e P + g (e P) - e P - i A := by abel
      _ = i A + i A - e P - i A := he
      _ = -(e P-i A) := by abel⟩
  obtain ⟨B,hB⟩ := (antiPointEquiv W V s ht e ha).surjective Q
  have h₃ : e (j B) = e P - i A := congrArg Subtype.val hB
  refine ⟨B,finiteExtensionPointMap_injective («L»:=L) V (e.injective ?_)⟩
  rw [ellipticNorm_map,quadratic_trace_pair V s hs (quadraticField_finrank d h),map_add,
    map_nsmul,map_nsmul]
  change e P + e (finiteExtensionGaloisMap V s P) = 2 • e (j B)
  rw [h₃,←neg_eq_iff_eq_neg.mpr (ha P)]
  change e P + -g (e P) = _
  rw [two_nsmul] at h₁ ⊢
  have he := congrArg (fun x => e P + e P - x) h₁
  calc
    e P + -g (e P) = e P + e P - (e P + g (e P)) := by abel
    _ = e P + e P - (i A + i A) := he
    _ = e P - i A + (e P - i A) := by abel

end SelmerRank.HigherRecord

