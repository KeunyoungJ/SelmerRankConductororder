import SelmerRank.CubicArchLatticeUnfolding
import SelmerRank.NormalizedFiberStabilizers

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open MulAction CubicSiegel NumberField

theorem cubicSection_stabilizer_finite {F : Type} [Field F] [CharZero F] (A B : F) :
    Finite (stabilizer (PGL(Fin 3,F))ᵐᵒᵖ
      (TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B))) := by
  let f := TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates A B)
  obtain ⟨_,hM⟩ := NormalizedFiber.cubic_stabilizer_list
  have hJ : ((cubicTangentMatrix (cubicWeierstrassCoordinates A B)).submatrix
      cubicWeierstrassProjection id).det ≠ 0 :=
    cubicSLChart_weierstrass_minor (by norm_num) (by norm_num) A B
  obtain ⟨L,_,hL⟩ := hM f _ 1 (by simp) (TernaryCubic.transform_one f) _ hJ
  let S := stabilizer (PGL(Fin 3,F))ᵐᵒᵖ f
  have h (g : S) : ∃ t : L, ∃ G : GL (Fin 3) F, G.val = t.val ∧ op (ProjGenLinGroup.mk G) = g.val := by
    obtain ⟨H,hH⟩ := ProjGenLinGroup.mk_surjective g.val.unop
    have he : op (ProjGenLinGroup.mk H) = g.val := unop_injective hH
    have hf : H.val.det ≠ 0 := H.det_ne_zero
    have hfix : f.transform H.val = f := by rw [←cubicProjective_smul_mk,he]; exact g.property
    obtain ⟨t,ht,z,hz,hzt⟩ := hL H.val hf hfix
    let u : Fˣ := Units.mk0 z hz
    let G := (GeneralLinearGroup.scalar (Fin 3) u)⁻¹ * H
    have hs : (GeneralLinearGroup.scalar (Fin 3) u).val = z • (1 : Matrix (Fin 3) (Fin 3) F) := by
      ext i j
      simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,u]
    have hh : GeneralLinearGroup.scalar (Fin 3) u * G = H := by dsimp [G]; group
    refine ⟨⟨t,ht⟩,G,?_,?_⟩
    ·
      have hm := congrArg Units.val hh
      rw [Units.val_mul,hs,smul_mul_assoc,Matrix.one_mul,hzt] at hm
      exact (smul_right_injective (M := Matrix (Fin 3) (Fin 3) F) hz) hm
    · rw [←he]
      apply congrArg op
      refine ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u,?_⟩
      refine Eq.trans ?_ hh
      apply Units.ext
      simp only [Units.val_mul,hs,smul_mul_assoc,Matrix.one_mul,mul_smul_comm,Matrix.mul_one]
  choose t G hG he using h
  apply Finite.of_injective t
  intro g g' hgg
  apply Subtype.ext
  rw [←he,←he,show G g = G g' from Units.ext (by rw [hG,hG,hgg])]

theorem cubicArchSection_stabilizer_finite (A B : ∀ v : InfinitePlace K, v.Completion) :
    Finite (stabilizer (CubicArchGroup K) (fun v =>
      TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v)))) := by
  let r : ArchSpace K := fun v => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates (A v) (B v))
  let S := stabilizer (CubicArchGroup K) r
  let T (v : InfinitePlace K) := stabilizer (PGL(Fin 3,v.Completion))ᵐᵒᵖ (r v)
  let : ∀ v, Finite (T v) := fun v => by
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
    exact cubicSection_stabilizer_finite (A v) (B v)
  let f : S → ∀ v, T v := fun g v => ⟨g.val v,congrFun g.property v⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext fun v => congrArg Subtype.val (congrFun h v)))

theorem cubicRationalStabilizer_finite (f : TernaryCubic K) (r : ArchSpace K) (u : CubicArchGroup K)
    (hu : u • r = archEmbed f) [Finite (stabilizer (CubicArchGroup K) r)] :
    Finite (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f) := by
  let G := CubicArchGroup K
  let : Finite (stabilizer G (archEmbed f)) :=
    hu ▸ Finite.of_equiv _ (stabilizerEquivStabilizerOfOrbitRel
      (show orbitRel G (ArchSpace K) r (u • r) from ⟨u⁻¹,inv_smul_smul u r⟩)).toEquiv
  let φ : stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f → stabilizer G (archEmbed f) :=
    fun g => ⟨cubicRationalArchMap g.val,by
      rw [mem_stabilizer_iff,←cubicRationalArchMap_smul]
      exact congrArg archEmbed g.property⟩
  exact Finite.of_injective φ (fun _ _ h => Subtype.ext (cubicRationalArchMap_injective (congrArg Subtype.val h)))

end SelmerRank
