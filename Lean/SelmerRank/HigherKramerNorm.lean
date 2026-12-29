import SelmerRank.HigherKramerReduction
import SelmerRank.HigherKramerTrace
import Mathlib.FieldTheory.Finite.GaloisField

/-! The point norm is surjective at a good prime in the
nonsplit unramified quadratic case away from six. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerTraceChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "L₀" => QuadraticField d h
variable (B : ValuationSubring (QuadraticField d h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField d h)) = LocalIntegers v)
local notation "T" => IsLocalRing.ResidueField B
local notation "g" => kramerResidueMap v d h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "f" => kramerIntegralMap v d h B hB

variable (W : WeierstrassCurve (LocalIntegers v)) [W.IsElliptic]
local notation "U" => W.map (ValuationSubring.subtype (LocalIntegers v))
local notation "V" => W.map φ

theorem quadratic_trace_pair {E M : Type} [Field E] [Field M] [Algebra E M]
    [FiniteDimensional E M] [IsGalois E M]
    (Y : WeierstrassCurve E) (s : M ≃ₐ[E] M) (hs : s ≠ 1)
    (hf : Module.finrank E M = 2) (Q : (Y⁄M).toAffine.Point) :
    finiteExtensionTrace Y Q = Q + finiteExtensionGaloisMap Y s Q := by
  have h : (Finset.univ : Finset (M ≃ₐ[E] M)) = {1,s} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hf,Finset.card_pair hs.symm]
  rw [finiteExtensionTrace,AddMonoidHom.finsetSum_apply,h,Finset.sum_pair hs.symm]
  exact congrArg (· + finiteExtensionGaloisMap Y s Q) (by
    change Affine.Point.map (W':=Y.toAffine) (AlgHom.id E M) Q = Q
    exact Affine.Point.map_id Q)

theorem kramer_reduction_norm (σ : L₀ ≃ₐ[F] L₀) (hσ : σ ≠ 1)
    (ht : ∀ x : L₀, σ x ∈ B ↔ x ∈ B)
    (Q : (U⁄L₀).toAffine.Point) :
    letI := (g).toAlgebra
    ∀ [FiniteDimensional k T] [IsGalois k T], Module.finrank k T = 2 →
      kramerResidueAut v d h B hB σ ht ≠ 1 →
      pointReduction A W (ellipticNorm U Q) = ellipticNorm V (kramerReduction v d h B hB W Q) := by
  let := (g).toAlgebra
  intro _ _ he hn
  apply finiteExtensionPointMap_injective (W:=V) (L:=T)
  rw [←kramer_reduction_base,ellipticNorm_map,ellipticNorm_map,
    quadratic_trace_pair U σ hσ (quadraticField_finrank d h),quadratic_trace_pair V _ hn he,
    map_add,kramer_reduction_action v d h B hB W σ ht]

include hB in
theorem kramer_norm_surjective [W.IsShortNF] (hv : (6:𝓞 K) ∉ v.asIdeal)
    (a : A) (ha : (a:F) = d.val) (hn : ¬ IsSquare (φ a)) :
    Function.Surjective (ellipticNorm (L:=L₀) U) := by
  let := (g).toAlgebra
  have h₂ := tameResidue_two_ne_zero v hv
  have hb := kramer_residue_basis v d h B hB a ha hn
  let : FiniteDimensional k T := Module.finite_of_finrank_pos (by rw [hb]; decide)
  let : Fintype k := Fintype.ofFinite _
  let z := ψ ⟨quadraticRoot d h,kramer_root_integral v d h B hB a ha⟩
  let : Finite T := Finite.of_surjective (fun x : k × k => (g) x.1 + (g) x.2 * z) (by
    intro x
    obtain ⟨b,c,he⟩ := kramer_residue_onto v d h B hB a ha hn x
    exact ⟨(φ b,φ c),he.symm⟩)
  let : Fintype T := Fintype.ofFinite _
  let : IsGalois k T := inferInstance
  let : (V).IsShortNF := by constructor <;> simp [WeierstrassCurve.map]
  let N := ellipticNorm (L:=L₀) U
  let r : (U).toAffine.Point →+ (V).toAffine.Point :=
    { toFun := pointReduction A W, map_zero' := rfl, map_add' := reduction_add A W }
  have hker : r.ker ≤ N.range := normReduction_kernel_le N (finiteExtensionPointMap U) r
    (fun x => by unfold N; rw [ellipticNorm_of_base,quadraticField_finrank])
    (fun x hx => good_reduction_halving v W hv x hx)
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  let ht := kramer_conjugate_integral v d h B hB a ha hn σ
  have hτ := kramer_conjugate_residue v d h B hB a ha hn σ hσ h₂
  obtain ⟨τ,hτ',hes⟩ := hτ
  have he : kramerResidueAut v d h B hB σ ht = τ := by
    ext x
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective (R:=B) x
    exact (hes y.val y.property ((ht _).mpr y.property)).symm
  intro P
  obtain ⟨S,hS⟩ := residue_trace_surjective V hb h₂ (r P)
  let e := kramerResidueEquiv v d h B hB W
  let j := liftedPointEquiv A B (f) W (fun _ => rfl)
  obtain ⟨Q,hQ⟩ := kramer_point_surjective v d h B hB a ha hn W (e S)
  let X := j.symm Q
  have hj : kramerReduction v d h B hB W X = S := by
    change e.symm (pointReduction B (W.map (f)) (j (j.symm Q))) = S
    rw [j.apply_symm_apply,hQ,e.symm_apply_apply]
  have hp : r (N X) = r P := by
    change pointReduction A W (ellipticNorm U X) = r P
    rw [kramer_reduction_norm v d h B hB W σ hσ ht X hb (he.trans_ne hτ'),hj]
    exact hS
  obtain ⟨Y,hY⟩ := hker (show P-N X ∈ r.ker from by rw [AddMonoidHom.mem_ker,map_sub,hp,sub_self])
  exact ⟨Y+X,by change N (Y+X) = P; rw [map_add,hY,sub_add_cancel]⟩

end SelmerRank.HigherRecord

