import SelmerRank.HigherKramerNorm
import SelmerRank.HigherKramerGeneralHalving
import SelmerRank.HigherKramerGeneralTrace
import SelmerRank.HigherKramerGeneralPoint

/-! The norm is surjective for an unramified quadratic extension
at an odd good place, including residue characteristic three. -/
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
local instance kramerGeneralTraceChar (v : FinitePrime K) : CharZero (LocalField v) :=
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

include hB in
theorem kramer_general_norm_surjective (h₁ : W.a₁=0) (h₃ : W.a₃=0) (h₂ : (2:k) ≠ 0)
    (a : A) (ha : (a:F) = d.val) (hn : ¬ IsSquare (φ a)) :
    Function.Surjective (ellipticNorm (L:=L₀) U) := by
  let := (g).toAlgebra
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
  let N := ellipticNorm (L:=L₀) U
  let r : (U).toAffine.Point →+ (V).toAffine.Point :=
    { toFun := pointReduction A W, map_zero' := rfl, map_add' := reduction_add A W }
  have hker : r.ker ≤ N.range := normReduction_kernel_le N (finiteExtensionPointMap U) r
    (fun x => by unfold N; rw [ellipticNorm_of_base,quadraticField_finrank])
    (fun x hx => kramer_general_halving v W h₁ h₃ h₂ x hx)
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  let ht := kramer_conjugate_integral v d h B hB a ha hn σ
  have hτ := kramer_conjugate_residue v d h B hB a ha hn σ hσ h₂
  obtain ⟨τ,hτ',hes⟩ := hτ
  have he : kramerResidueAut v d h B hB σ ht = τ := by
    ext x
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective (R:=B) x
    exact (hes y.val y.property ((ht _).mpr y.property)).symm
  intro P
  obtain ⟨S,hS⟩ := general_residue_trace_surjective V (by simp [h₁]) (by simp [h₃]) hb h₂ (r P)
  let e := kramerResidueEquiv v d h B hB W
  let j := liftedPointEquiv A B (f) W (fun _ => rfl)
  obtain ⟨Q,hQ⟩ := kramer_general_point_surjective v d h B hB a ha hn W h₁ h₃ (e S)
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



