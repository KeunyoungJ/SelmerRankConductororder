import SelmerRank.HigherAtlasLine
import SelmerRank.HigherVolumeDet

/-! Comparing a determinant on the function field with the local
top differential and the boundary generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open AlgebraicGeometry Algebra Module KaehlerDifferential CategoryTheory
open scoped Classical TensorProduct
namespace SelmerRank.HigherRecord
open Conductor.Diagonal

theorem stalk_ideal_iSup {W : Scheme.{0}} (I : W.IdealSheafData) (x : W) :
    (⨆ (U : W.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (W.presheaf.germ U.1 x hx).hom) =
      stalkIdeal I x := by
  apply le_antisymm
  · exact iSup_le fun U => iSup_le fun hx => (stalk_ideal_open I U x hx).symm.le
  · obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (U:=⊤) (x:=x) (by simp)
    exact le_iSup₂_of_le ⟨U,hU⟩ hx (stalk_ideal_open I ⟨U,hU⟩ x hx).le

variable {S T F : Type} [CommRing S] [Field T] [Field F]
    [Algebra ℚ S] [Algebra ℚ T] [Algebra ℚ F]
    [Algebra S T] [Algebra S F] [Algebra T F]
    [IsScalarTower ℚ S T] [IsScalarTower ℚ S F] [IsScalarTower ℚ T F] [IsScalarTower S T F]
    {n : ℕ}

def genericDeterminant (ψ : ⋀[F]^n Ω[F⁄ℚ] →ₗ[F] F) (b : Basis (Fin n) T Ω[T⁄ℚ]) : F :=
  ψ (exteriorPower.ιMulti F n (fun i => KaehlerDifferential.map ℚ ℚ T F (b i)))

theorem canonical_determinant_compare (ψ : ⋀[F]^n Ω[F⁄ℚ] →ₗ[F] F)
    (b : Basis (Fin n) T Ω[T⁄ℚ]) (z : Fin n → S) :
    ψ (exteriorPower.ιMulti F n (fun i => KaehlerDifferential.map ℚ ℚ S F (D ℚ S (z i)))) =
      algebraMap T F (b.det (fun i => D ℚ T (algebraMap S T (z i)))) * genericDeterminant ψ b := by
  have he := exterior_basis_value (KaehlerDifferential.map ℚ ℚ T F) ψ b
    (fun i => D ℚ T (algebraMap S T (z i)))
  have h : (fun i => KaehlerDifferential.map ℚ ℚ T F (D ℚ T (algebraMap S T (z i)))) =
      (fun i => KaehlerDifferential.map ℚ ℚ S F (D ℚ S (z i))) := by
    funext i
    rw [←map_D ℚ ℚ S T,differential_compose]
  rw [h] at he
  exact he


theorem canonical_scalar_compare (ψ : ⋀[F]^n Ω[F⁄ℚ] →ₗ[F] F)
    (b : Basis (Fin n) T Ω[T⁄ℚ]) (z : Fin n → S)
    (a : S) (u v : Sˣ) (g gη : F) (r c cη s sη : T)
    (ha : a ≠ 0) (hg : g ≠ 0) (hgη : gη ≠ 0)
    (hm : Function.Injective (algebraMap S F))
    (hdet : ψ (exteriorPower.ιMulti F n (fun i => KaehlerDifferential.map ℚ ℚ S F (D ℚ S (z i)))) =
      algebraMap S F (a * u.val) * g)
    (hvol : algebraMap S T v.val = c * (cη * b.det (fun i => D ℚ T (algebraMap S T (z i)))))
    (hb : algebraMap S T a = s * sη)
    (hr : algebraMap T F r = gη / g) :
    genericDeterminant ψ b ≠ 0 ∧
      algebraMap T F (c * s / r) * (algebraMap T F cη * algebraMap T F sη * gη / genericDeterminant ψ b) =
        algebraMap S F (v / u).val := by
  rw [canonical_determinant_compare ψ b z,map_mul] at hdet
  let : Nontrivial S := ⟨⟨a,0,ha⟩⟩
  have hn := (map_ne_zero_iff _ hm).mpr ha
  have hu := (map_ne_zero_iff _ hm).mpr u.ne_zero
  have hdet0 : genericDeterminant ψ b ≠ 0 :=
    right_ne_zero_of_mul (hdet.symm ▸ mul_ne_zero (mul_ne_zero hn hu) hg)
  have hv := congrArg (algebraMap T F) hvol
  rw [←IsScalarTower.algebraMap_apply S T F,map_mul,map_mul] at hv
  have ht := congrArg (algebraMap T F) hb
  rw [←IsScalarTower.algebraMap_apply S T F,map_mul] at ht
  refine ⟨hdet0,?_⟩
  have he : algebraMap S F (v/u).val = algebraMap S F v.val / algebraMap S F u.val := by
    rw [eq_div_iff hu,←map_mul,←Units.val_mul,div_mul_cancel]
  rw [map_div₀,map_mul,hr,he,hv]
  field_simp
  linear_combination -algebraMap T F c * algebraMap T F cη * hdet -
    algebraMap T F c * algebraMap T F cη * algebraMap S F u.val * g * ht

end SelmerRank.HigherRecord
