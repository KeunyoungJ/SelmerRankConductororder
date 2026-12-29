import SelmerRank.HigherPfaffianUnitDescent
import SelmerRank.HigherPfaffianUnitOrbit
import SelmerRank.PfaffianSectionDiscriminant

/-! The inverse congruence of the two alternating forms recovers a rational
Pfaffian zero from the Lang solution. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)
open WeierstrassCurve IsLocalRing

theorem unit_rational_point {k : Type} [Field k] [Algebra k F] (x : Fin 50 → k)
    (g h : M) (hh : h.det ≠ 0) (U : WeierstrassCurve F) [U.IsShortNF] [U.IsElliptic]
    (Q : U.toAffine.Point) (c : F) (v : N → k)
    (hv : algebraMap k F ∘ v = c • (g *ᵥ pfaffianPoint U Q)) (h₂ : (2:F) ≠ 0)
    (he : pfaffianVectorTransform (algebraMap k F ∘ x) g h =
      SectionKernel.pfaffianSection U.a₄ U.a₆) :
    HigherLocalModels.pointFive x v := by
  apply (pfaffian_point_map (algebraMap k F) x v).mp
  rw [hv]
  let y := algebraMap k F ∘ x
  let u := g *ᵥ pfaffianPoint U Q
  let B := pfaffianForm (SectionKernel.pfaffianSection U.a₄ U.a₆) (pfaffianPoint U Q)
  have hs : B.transpose = -B := coordinate_skew _ _
  have hd (i : N) : B i i = 0 := by
    have e : B i i = -B i i := congrArg (fun b : M => b i i) hs
    exact (mul_eq_zero.mp (show (2:F) * B i i = 0 by linear_combination e)).resolve_left h₂
  have hp := unit_all_pfaffians B hs hd (pfaffian_point_mem U Q)
  have hB : B = h.transpose * pfaffianForm y u * h := by
    unfold B
    rw [←he,residue_form_transform h₂]
  have hc := HigherLocalModels.congruence B hp h⁻¹
  have hu : h⁻¹.transpose * B * h⁻¹ = pfaffianForm y u := by
    rw [hB,←mul_assoc,←mul_assoc,←transpose_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),
      transpose_one,one_mul,mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),mul_one]
  rw [hu] at hc
  change HigherLocalModels.pointFive y (c • u)
  unfold HigherLocalModels.pointFive pfaffianCurvePoint
  rw [show pfaffianEvaluation _ (c • u) = _ from pfaffian_form_smul y u c]
  simp only [Matrix.smul_apply,smul_eq_mul,pfaffianFour,pfaffianForm] at hc ⊢
  exact ⟨by linear_combination c^2 * hc 0 1 2 3, by linear_combination c^2 * hc 0 1 2 4,
    by linear_combination c^2 * hc 0 1 3 4, by linear_combination c^2 * hc 0 2 3 4,
    by linear_combination c^2 * hc 1 2 3 4⟩

theorem unit_section_elliptic {R : Type} [CommRing R] (a b : R)
    (hd : IsUnit (pfaffianDiscriminant (SectionKernel.pfaffianSection a b))) :
    (WeierstrassCurve.mk 0 0 0 a b).IsElliptic := by
  rw [isElliptic_iff]
  apply isUnit_of_mul_isUnit_right (x:=(32:R))
  rw [pfaffianSection_discriminant] at hd
  convert hd using 1
  simp [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  ring


theorem unit_descent [CharZero F] [IsAlgClosed F] (A : ValuationSubring F)
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra R A] [Fintype (ResidueField R)]
    [Algebra (ResidueField R) (ResidueField A)] [IsAlgClosure (ResidueField R) (ResidueField A)]
    (hr : ∀ z : R, IsLocalRing.residue A (algebraMap R A z) =
      algebraMap (ResidueField R) (ResidueField A) (IsLocalRing.residue R z))
    (τ : A ≃ₐ[R] A) (ht : ∀ z : A, IsLocalRing.residue A (τ z) = IsLocalRing.residue A z ^ Fintype.card (ResidueField R))
    (x : Fin 50 → R) (h₂ : IsUnit (2:R)) (h₃ : IsUnit (3:R))
    (hx : IsUnit (pfaffianDiscriminant x)) :
    HigherLocalModels.solubleFive (IsLocalRing.residue R ∘ x) := by
  let j := algebraMap R A
  let φ := IsLocalRing.residue A
  let ι := algebraMap (ResidueField R) (ResidueField A)
  obtain ⟨a,b,G,H,hd,he⟩ := unit_integral_orbit A j x h₂ h₃ hx
  have hG : G.det ≠ 0 := fun hg => by rw [hg,zero_mul] at hd; exact zero_ne_one hd
  have hH : H.det ≠ 0 := fun hh => by rw [hh,zero_pow (by decide),mul_zero] at hd; exact zero_ne_one hd
  have hu : IsUnit (pfaffianDiscriminant (SectionKernel.pfaffianSection (j a) (j b))) := by
    rw [←he,pfaffianActionMatrix_charZero_relative pfaffian_relative _ G H hG hH,hd,one_pow,one_mul,
      show j ∘ x = fun i => j (x i) from rfl,←pfaffianDiscriminant_map]
    exact hx.map j
  let W : WeierstrassCurve A := ⟨0,0,0,j a,j b⟩
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := unit_section_elliptic _ _ hu
  let D : WeierstrassCurve (ResidueField R) := ⟨0,0,0,IsLocalRing.residue R a,IsLocalRing.residue R b⟩
  let : D.IsShortNF := ⟨rfl,rfl,rfl⟩
  let V := W.map φ
  let : V.IsShortNF := by constructor <;> simp [V,W,WeierstrassCurve.map]
  let : V.IsElliptic := inferInstanceAs (W.map φ).IsElliptic
  have hV : V = D⁄(ResidueField A) := by
    ext <;> simp [V,W,D,j,φ,WeierstrassCurve.baseChange,WeierstrassCurve.map,hr]
  let : D.IsElliptic := by
    have h := (isElliptic_iff W).mp inferInstance
    have hv := h.map φ
    rw [←map_Δ,show W.map φ = D⁄(ResidueField A) from hV,WeierstrassCurve.baseChange,map_Δ] at hv
    exact (isElliptic_iff D).mpr (isUnit_iff_ne_zero.mpr (fun hz => hv.ne_zero (by rw [hz,map_zero])))
  have h₂' : (2:ResidueField R) ≠ 0 := by rw [←map_ofNat (IsLocalRing.residue R) 2]; exact (h₂.map (IsLocalRing.residue R)).ne_zero
  have h₂'' : (2:ResidueField A) ≠ 0 := by rw [←map_ofNat φ 2,←map_ofNat j 2]; exact ((h₂.map j).map φ).ne_zero
  have hc : (G.map φ).det * (H.map φ).det^2 = 1 := by
    rw [←RingHom.mapMatrix_apply,←RingHom.mapMatrix_apply,←RingHom.map_det,←RingHom.map_det,←map_pow,←map_mul,hd,map_one]
  have hg : (G.map φ).det ≠ 0 := fun hz => by rw [hz,zero_mul] at hc; exact zero_ne_one hc
  have hh : (H.map φ).det ≠ 0 := fun hz => by rw [hz,zero_pow (by decide),mul_zero] at hc; exact zero_ne_one hc
  obtain ⟨T,hT⟩ := unit_automorphisms A W x G H hd he ⟨a,rfl⟩ ⟨b,rfl⟩ τ
  obtain ⟨Q,v,c,hv,_,h⟩ := unit_rational_action D h₂' V hV _ _ hg (fun i j => ht (G i j)) T hT
  refine ⟨v,hv,unit_rational_point _ _ _ hh V Q c v h h₂'' ?_⟩
  have e := pfaffianActionVector_map φ G H (j ∘ x)
  rw [he,pfaffianSection_map,show (fun i => φ ((j ∘ x) i)) = ι ∘ (IsLocalRing.residue R ∘ x) from funext (fun i => hr (x i))] at e
  rw [←pfaffianActionMatrix_field]
  exact e.symm

end SelmerRank.HigherRecord
