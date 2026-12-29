import SelmerRank.HigherOrrSL
import SelmerRank.HigherOrrNormalization
import SelmerRank.HigherOrrRational
import SelmerRank.QuarticProjectiveTopology

/-! Transpose takes the lower parabolic to the upper parabolic in
the opposite projective group. A scalar and a compact phase reduce
its archimedean cover to determinant one. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix MulOpposite Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
open HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed
variable {K F : Type} [Field K] [Field F] {n : ℕ}

def projectiveTranspose : GL (Fin n) F →* (PGL(Fin n,F))ᵐᵒᵖ where
  toFun g := op (ProjGenLinGroup.mk (dualGL n g)⁻¹)
  map_one' := by rw [map_one,inv_one,map_one,op_one]
  map_mul' g h := by rw [map_mul,_root_.mul_inv_rev,map_mul,op_mul]

theorem projective_transpose_continuous [TopologicalSpace F] [IsTopologicalRing F] :
    Continuous (projectiveTranspose (n:=n) (F:=F)) :=
  opHomeomorph.continuous.comp (projectiveGL_mk_continuous.comp (dualGL_continuous (n:=n)).inv)

theorem projective_transpose_surj : Function.Surjective (projectiveTranspose (n:=n) (F:=F)) := by
  intro x
  obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective x.unop
  refine ⟨dualGL n g⁻¹,?_⟩
  change op (ProjGenLinGroup.mk (dualGL n (dualGL n g⁻¹))⁻¹) = _
  rw [dualGL_involutive,inv_inv,hg,op_unop]

theorem projective_transpose_scalar (u : Fˣ) :
    projectiveTranspose (GeneralLinearGroup.scalar (Fin n) u) = 1 := by
  have h : (dualGL n (GeneralLinearGroup.scalar (Fin n) u))⁻¹ = GeneralLinearGroup.scalar (Fin n) u := by
    rw [dualGL_scalar,←map_inv,inv_inv]
  change op (ProjGenLinGroup.mk _) = _
  rw [h,ProjGenLinGroup.mk_scalar,op_one]


theorem projective_det_one (v : InfinitePlace K) (x : (PGL(Fin (n+1),v.Completion))ᵐᵒᵖ) :
    ∃ y : GL (Fin (n+1)) v.Completion, GeneralLinearGroup.det y = 1 ∧
      ∃ c ∈ orrUnitaryGroup v (n+1), x = projectiveTranspose (y*c) := by
  obtain ⟨g,rfl⟩ := projective_transpose_surj x
  obtain ⟨t,ht⟩ := norm_rescale v (GeneralLinearGroup.det g) (n+1) (by omega)
  let b := g * GeneralLinearGroup.scalar (Fin (n+1)) t
  have hb : ‖(GeneralLinearGroup.det b).val‖ = 1 := by
    unfold b
    rw [map_mul,GeneralLinearGroup.det_scalar,Fintype.card_fin]
    exact ht
  let c := phaseBlock n (GeneralLinearGroup.det b)
  refine ⟨b*c⁻¹,determinant_phase v b,c,orr_phase_mem v n _ hb,?_⟩
  rw [inv_mul_cancel_right]
  unfold b
  rw [map_mul,projective_transpose_scalar,mul_one]


abbrev ProjectiveArch (K : Type) [Field K] (n : ℕ) :=
  ∀ v : InfinitePlace K, (PGL(Fin (n+1),v.Completion))ᵐᵒᵖ

def projectiveArchMap (K : Type) [Field K] (n : ℕ) : ArchBlock K n →* ProjectiveArch K n :=
  MonoidHom.pi fun v => projectiveTranspose.comp (Pi.evalMonoidHom _ v)

def projectiveCompact (K : Type) [Field K] (n : ℕ) : Subgroup (ProjectiveArch K n) :=
  Subgroup.pi univ fun v => (orrUnitaryGroup v (n+1)).map projectiveTranspose

theorem projective_compact : IsCompact (projectiveCompact K n : Set (ProjectiveArch K n)) :=
  isCompact_univ_pi fun v => (orr_unitary_compact v (n+1)).image projective_transpose_continuous

theorem projective_arch_continuous : Continuous (projectiveArchMap K n) :=
  continuous_pi fun v => projective_transpose_continuous.comp (continuous_apply v)

theorem projective_map_rational (g : GL (Fin (n+1)) K) (v : InfinitePlace K) :
    projectiveArchMap K n (blockMap K n g) v =
      op (ProjGenLinGroup.map (algebraMap K v.Completion) (projectiveTranspose g).unop) := by
  change op (ProjGenLinGroup.mk (dualGL _ (GeneralLinearGroup.map _ g))⁻¹) =
    op (ProjGenLinGroup.map _ (ProjGenLinGroup.mk (dualGL _ g)⁻¹))
  rw [ProjGenLinGroup.map_mk,map_inv]
  exact congrArg (fun b : GL (Fin (n+1)) v.Completion => op (ProjGenLinGroup.mk b⁻¹))
    (dual_gl_map (algebraMap K v.Completion) g).symm


theorem projective_orr_cover [NumberField K] (h : OrrSL K n) :
    ∃ (D : Finset (GL (Fin (n+1)) K)) (Ω : Set (ArchBlock K n)) (t : ℝ),
      0 < t ∧ IsCompact Ω ∧ (∀ w ∈ Ω, ∀ v, w v ∈ lowerGroup _ _) ∧
      ∀ x : ProjectiveArch K n, ∃ γ : SpecialLinearGroup (Fin (n+1)) (𝓞 K),
        ∃ d ∈ D, ∃ w ∈ Ω, ∃ (r : Fin (n+1) → ℝ) (hr : ∀ i, 0 < r i),
        (∀ i : Fin n, t ≤ r i.succ / r i.castSucc) ∧
        ∃ c ∈ projectiveCompact K n, x = projectiveArchMap K n (blockMap K n (SpecialLinearGroup.mapGL K γ)) *
          (projectiveArchMap K n (blockMap K n d) *
            (projectiveArchMap K n w * projectiveArchMap K n (fun v => orrDiagonal v r hr) * c)) := by
  obtain ⟨D,Ω,t,ht,hΩ,_,hw,h⟩ := h
  refine ⟨D,Ω,t,ht,hΩ,fun w hw' v => (hw w hw' v).1,?_⟩
  intro x
  choose y hy q hq hx using fun v => projective_det_one v (x v)
  obtain ⟨γ,d,hd,w,hw',r,hr,_,hrat,c,hc,he⟩ := h y hy
  refine ⟨γ,d,hd,w,hw',r,hr,hrat,projectiveArchMap K n (c*q),?_,?_⟩
  · intro v _
    exact ⟨_,(orrUnitaryGroup v _).mul_mem (hc v).1 (hq v),rfl⟩
  · have hx' : x = projectiveArchMap K n (y*q) := funext hx
    rw [hx',he]
    simp only [map_mul,_root_.mul_assoc]

end SelmerRank.HigherRecord
