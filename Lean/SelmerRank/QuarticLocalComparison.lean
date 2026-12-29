import SelmerRank.QuarticDescent
import SelmerRank.QuarticHalfNaturality

/-! The local Kummer comparison for the quartic invariant fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite NumberField
open scoped Classical MatrixGroups NumberField

namespace SelmerRank.QuarticPoint
variable {F M : Type} [Field F] [Field M] [CharZero F] [CharZero M]

theorem transform_map (φ : F →+* M) (f : BinaryQuartic F) (g : PGL(Fin 2,F)) :
    (op g • f).map φ = op (ProjGenLinGroup.map φ g) • f.map φ := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [quarticProjective_smul_mk,ProjGenLinGroup.map_mk,quarticProjective_smul_mk]
  exact BinaryQuartic.map_transform _ _ _

omit [CharZero F] [CharZero M] in
theorem map_comp_apply {N : Type} [Field N] (φ : F →+* M) (ψ : M →+* N)
    (g : PGL(Fin 2,F)) :
    ProjGenLinGroup.map ψ (ProjGenLinGroup.map φ g) = ProjGenLinGroup.map (ψ.comp φ) g := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk,ProjGenLinGroup.map_mk]
  rfl

end SelmerRank.QuarticPoint

namespace SelmerRank.QuarticDescent
open QuarticPoint
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "W" => shortCurve p
local notation "Kbar" => AlgebraicClosure K
local notation "j" => algebraMap K Kbar

theorem geometric_equiv_eq (s : Stabilizer (W⁄Kbar)) :
    equiv (W⁄Kbar) s = geometricQuarticStabilizerTorsionEquiv p s := by
  apply (branch_bijective (W⁄Kbar)).1
  rw [equiv_branch]
  have hb (P : GeometricTorsion W 2) :
      branch (W⁄Kbar) P = geometricTwoTorsionBranch p P := by
    rcases P with ⟨P,hP⟩
    cases P <;> rfl
  rw [hb]
  exact (Equiv.apply_symm_apply (Equiv.ofBijective _ (geometricTwoTorsionBranch_bijective p)) _).symm

theorem rho_cocycle (f : Fiber p) (σ : GaloisAut K) :
    rho (W⁄Kbar) ⟨(cocycle p f).val σ,(cocycle p f).torsion σ⟩ =
      (transport p f)⁻¹ * conjugate σ (transport p f) := by
  unfold rho
  have he : (equiv (W⁄Kbar)).symm
      ⟨(cocycle p f).val σ,(cocycle p f).torsion σ⟩ = diff p f σ := by
    apply (equiv (W⁄Kbar)).injective
    rw [Equiv.apply_symm_apply]
    exact (geometric_equiv_eq p (diff p f σ)).symm
  rw [he]
  rfl

section Extension
variable {M : Type} [Field M] [Algebra K M] [CharZero M]
local notation "N" => AlgebraicClosure M
local notation "k" => (algebraMap K M)
local notation "l" => (algebraMap M N)
local notation "WN" => (W⁄N)
def localTransport (i : Kbar →ₐ[K] N) (f : Fiber p) : PGL(Fin 2,N) :=
  ProjGenLinGroup.map (n:=Fin 2) i.toRingHom (transport p f)

theorem localTransport_spec (i : Kbar →ₐ[K] N) (f : Fiber p) :
    op (localTransport (M:=M) p i f) • (f.val.map k).map l = canonical WN := by
  have he := congrArg (fun q : BinaryQuartic Kbar => q.map i.toRingHom) (transport_spec p f)
  rw [transform_map] at he
  have hm : (f.val.map j).map i.toRingHom = (f.val.map k).map l := by
    cases f.val
    simp [BinaryQuartic.map,i.commutes,IsScalarTower.algebraMap_apply K M N]
  rw [hm] at he
  exact he.trans (by simp [geometricCanonicalQuartic,canonical,trivialQuartic_map,i.commutes,shortCurve])

omit [CharZero M] in
theorem conjugate_local (i : Kbar →ₐ[K] N) (f : Fiber p) (σ : GaloisAut M) :
    ProjGenLinGroup.map σ.toRingHom (localTransport (M:=M) p i f) =
      ProjGenLinGroup.map i.toRingHom (conjugate (restriction i σ) (transport p f)) := by
  rw [localTransport,conjugate,map_comp_apply,map_comp_apply]
  have he : σ.toRingHom.comp i.toRingHom = i.toRingHom.comp (restriction i σ).toRingHom :=
    RingHom.ext (fun x => (restriction_commutes i σ x).symm)
  rw [he]

theorem localTransport_diff (i : Kbar →ₐ[K] N) (f : Fiber p) (σ : GaloisAut M) :
    (localTransport (M:=M) p i f)⁻¹ * ProjGenLinGroup.map σ.toRingHom (localTransport (M:=M) p i f) =
      rho WN ⟨extensionPointMap W i ((cocycle p f).val (restriction i σ)),by
        rw [←map_nsmul,(cocycle p f).torsion,map_zero]⟩ := by
  rw [conjugate_local (M:=M) p i f σ,localTransport,←map_inv,←map_mul,←rho_cocycle,rho_map]
  rfl

omit [NumberField K] [CharZero M] in
theorem localRational_fixed (P : (W⁄M).toAffine.Point) (σ : GaloisAut M) :
    extensionGaloisMap W σ (extensionRationalMap W P) = extensionRationalMap W P := by
  cases P with
  | zero => rfl
  | some x y h =>
    apply Affine.Point.some.injEq .. |>.mpr
    exact ⟨σ.commutes x,σ.commutes y⟩

theorem half_diff (Q : (WN).toAffine.Point) (P : (W⁄M).toAffine.Point)
    (hQ : 2 • Q=extensionRationalMap W P) (σ : GaloisAut M) :
    ∃ h : 2 • (extensionGaloisMap W σ Q-Q)=0,
      (halfPGL WN Q)⁻¹ * ProjGenLinGroup.map σ.toRingHom (halfPGL WN Q) =
        rho WN ⟨extensionGaloisMap W σ Q-Q,h⟩ := by
  have hd : 2 • extensionGaloisMap W σ Q = 2 • Q := by
    rw [← map_nsmul,hQ,localRational_fixed]
  have h := halfMatrix_diff WN Q (extensionGaloisMap W σ Q) hd
  have hm := halfPGL_map W (σ.toAlgHom.restrictScalars K) Q
  change ProjGenLinGroup.map σ.toRingHom (halfPGL WN Q) =
    halfPGL WN (extensionGaloisMap W σ Q) at hm
  rw [hm,h,inv_mul_cancel_left]
  exact ⟨_,rfl⟩

theorem half_model_spec (Q : (WN).toAffine.Point) (P : (W⁄M).toAffine.Point)
    (hQ : 2 • Q=extensionRationalMap W P) :
    op (halfPGL WN Q) • (pointModel (W⁄M) P).map l = canonical WN := by
  have h := halfPGL_spec WN Q
  rw [hQ] at h
  rw [show (pointModel (W⁄M) P).map l =
      pointModel WN (extensionRationalMap W P) from pointModel_map W (IsScalarTower.toAlgHom K M N) P]
  exact h


def LocalModel (f : Fiber p) : Prop :=
  ∃ (P : (W⁄M).toAffine.Point) (g : PGL(Fin 2,M)),
    op g • f.val.map k = pointModel (W⁄M) P

theorem localModel_of_kummer (i : Kbar →ₐ[K] N) (f : Fiber p)
    (hc : LocalKummerCondition (L:=M) W i (cocycle p f)) : LocalModel (M:=M) p f := by
  obtain ⟨Q,⟨P,hQ⟩,hc⟩ := hc
  let T := localTransport (M:=M) p i f
  let H := halfPGL WN Q
  let g := T*H⁻¹
  have hg : projectiveLinearFixed g := by
    intro σ
    let γ := ProjGenLinGroup.map (n:=Fin 2) σ.toRingHom
    obtain ⟨h,hh⟩ := half_diff p Q P hQ σ
    have ht := localTransport_diff (M:=M) p i f σ
    have he : T⁻¹*γ T=H⁻¹*γ H := ht.trans (by
      rw [show (⟨extensionPointMap W i ((cocycle p f).val (restriction i σ)),_⟩ : Torsion WN) =
          ⟨extensionGaloisMap W σ Q-Q,h⟩ from Subtype.ext (hc σ)]
      exact hh.symm)
    change γ (T*H⁻¹)=T*H⁻¹
    have ht' : γ T=T*(H⁻¹*γ H) := by rw [←he]; group
    rw [map_mul,map_inv,ht']
    group
  obtain ⟨g₀,hg₀⟩ := (projectiveLinear_fixed_iff_range g).mp hg
  refine ⟨P,g₀,BinaryQuartic.map_injective l ?_⟩
  change (op g₀ • f.val.map k).map l = (pointModel (W⁄M) P).map l
  rw [transform_map,hg₀]
  change op (T*H⁻¹) • (f.val.map k).map l = _
  rw [op_mul,mul_smul,show op T • (f.val.map k).map l=canonical WN from localTransport_spec (M:=M) p i f,
    ← half_model_spec p Q P hQ,op_inv,inv_smul_smul]

theorem kummer_of_localModel (i : Kbar →ₐ[K] N) (f : Fiber p)
    (hm : LocalModel (M:=M) p f) : LocalKummerCondition (L:=M) W i (cocycle p f) := by
  obtain ⟨P,g,hg⟩ := hm
  obtain ⟨Q,hQ⟩ := geometric_doubling_surjective WN (extensionRationalMap W P)
  change 2 • Q = extensionRationalMap W P at hQ
  let T := localTransport (M:=M) p i f
  let H := halfPGL WN Q
  let g' := ProjGenLinGroup.map (n:=Fin 2) l g
  have hg' : op g' • (f.val.map k).map l = (pointModel (W⁄M) P).map l := by
    rw [←transform_map,hg]
  let s : Stabilizer WN := ⟨op (T⁻¹*g'*H),by
    change op (T⁻¹*g'*H) • canonical WN=canonical WN
    have ht : op T • (f.val.map k).map l=canonical WN := localTransport_spec (M:=M) p i f
    rw [op_mul,op_mul,mul_smul,mul_smul,←ht,op_inv,inv_smul_smul,hg']
    exact (half_model_spec p Q P hQ).trans ht.symm⟩
  let R := equiv WN s
  have hr : rho WN R=T⁻¹*g'*H := by
    rw [rho,Equiv.symm_apply_apply]
    rfl
  let Q' := Q-R.val
  have hQ' : 2 • Q'=extensionRationalMap W P := by
    dsimp [Q']
    rw [nsmul_sub,hQ,R.property,sub_zero]
  have hh := halfMatrix_diff WN Q Q' (hQ'.trans hQ.symm)
  have hneg : -R.val=R.val := neg_eq_iff_add_eq_zero.mpr ((two_nsmul _).symm.trans R.property)
  have hd : (⟨Q'-Q,by rw [nsmul_sub,hQ',hQ,sub_self]⟩ : Torsion WN) = R := by
    apply Subtype.ext
    change Q-R.val-Q=R.val
    rw [show Q-R.val-Q= -R.val by abel,hneg]
  rw [hd] at hh
  have hr2 : rho WN R*rho WN R=1 := by
    rw [←rho_add]
    have he : (⟨R.val+R.val,by rw [nsmul_add,R.property,add_zero]⟩ : Torsion WN) = ⟨0,by simp⟩ :=
      Subtype.ext ((two_nsmul _).symm.trans R.property)
    rw [he,rho_zero]
  have hT : T = g'*halfPGL WN Q' := by
    rw [hh,←mul_assoc]
    have he : g'*H=T*rho WN R := by rw [hr]; group
    rw [he,mul_assoc,hr2,mul_one]
  refine ⟨Q',⟨P,hQ'⟩,?_⟩
  intro σ
  obtain ⟨h,hh⟩ := half_diff p Q' P hQ' σ
  have ht := localTransport_diff (M:=M) p i f σ
  have hf : ProjGenLinGroup.map σ.toRingHom g'=g' :=
    (projectiveLinear_fixed_iff_range g').mpr ⟨g,rfl⟩ σ
  change T⁻¹ * ProjGenLinGroup.map σ.toRingHom T = _ at ht
  rw [hT,map_mul,hf] at ht
  have he : (g'*halfPGL WN Q')⁻¹*(g'*ProjGenLinGroup.map σ.toRingHom (halfPGL WN Q')) =
      (halfPGL WN Q')⁻¹ * ProjGenLinGroup.map σ.toRingHom (halfPGL WN Q') := by group
  rw [he,hh] at ht
  exact congrArg Subtype.val (rho_injective WN ht.symm)

theorem local_model_iff (i : Kbar →ₐ[K] N) (f : Fiber p) :
    LocalModel (M:=M) p f ↔ localKummerImage (L:=M) W i (orbitClass p f) :=
  ⟨kummer_of_localModel p i f,localModel_of_kummer p i f⟩

end Extension
end SelmerRank.QuarticDescent
