import SelmerRank.HigherOrrProjection
import SelmerRank.HigherOrrNormalization

/-! Split a normalized representative into its two special-linear
matrices and a compact phase, uniformly over the infinite places. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {m n k s : ℕ} {a b : ℤ}
    (h : ((m+1:ℕ):ℤ)*k*a+((n+1:ℕ):ℤ)*b=0)
local notation "H" => (fun v : InfinitePlace K => Ker (InfinitePlace.Completion v) (m+1) (n+1) k ⧸ Center (InfinitePlace.Completion v) h)
local notation "π" => (fun v : InfinitePlace K => MonoidHom.comp
  (QuotientGroup.mk' (Center (InfinitePlace.Completion v) h)) (dualKer (m+1) (n+1) k))

theorem orr_phase (O : OrrBlock K m s) (P : OrrBlock K n s) (v : InfinitePlace K)
    (g : Ker v.Completion (m+1) (n+1) k)
    (hg : ‖g.val.1.val.det‖ = 1 ∧ ‖g.val.2.val.det‖ = 1) :
    ∃ (x : GL (Fin (m+1)) v.Completion) (y : GL (Fin (n+1)) v.Completion)
      (hx : GeneralLinearGroup.det x = 1) (hy : GeneralLinearGroup.det y = 1)
      (c : Ker v.Completion (m+1) (n+1) k),
      c.val.1 ∈ O.C v ∧ c.val.2 ∈ P.C v ∧ g = make x y hx hy * c := by
  let l := phaseBlock m (GeneralLinearGroup.det g.val.1)
  let r := phaseBlock n (GeneralLinearGroup.det g.val.2)
  let c : Ker v.Completion (m+1) (n+1) k := ⟨(l,r),by
    change GeneralLinearGroup.det l ^ k * GeneralLinearGroup.det r = 1
    dsimp only [l,r]
    rw [phase_block_det,phase_block_det]
    exact g.property⟩
  refine ⟨_,_,determinant_phase v g.val.1,determinant_phase v g.val.2,c,
    O.phase v _ hg.1,P.phase v _ hg.2,?_⟩
  exact Subtype.ext (Prod.ext (inv_mul_cancel_right _ _).symm (inv_mul_cancel_right _ _).symm)

theorem orr_representative (O : OrrBlock K m s) (P : OrrBlock K n s) (g : ∀ v, H v)
    (hn : ∀ v : InfinitePlace K, ∀ (x : Ker v.Completion (m+1) (n+1) k), ∃ t : v.Completionˣ,
      let y := x * matrixCentralTorus _ _ _ _ _ h t
      ‖y.val.1.val.det‖ = 1 ∧ ‖y.val.2.val.det‖ = 1) :
    ∃ (x : ArchBlock K m) (y : ArchBlock K n)
      (hx : ∀ v, GeneralLinearGroup.det (x v) = 1) (hy : ∀ v, GeneralLinearGroup.det (y v) = 1)
      (c : ∀ v : InfinitePlace K, Ker v.Completion (m+1) (n+1) k),
      (∀ v, (c v).val.1 ∈ O.C v ∧ (c v).val.2 ∈ P.C v) ∧
      ∀ v, g v = π v (make (x v) (y v) (hx v) (hy v) * c v) := by
  choose z hz using fun v => dual_projection_surjective h (g v)
  choose t ht using fun v => hn v (z v)
  choose x y hx hy c hc hd he using fun v => orr_phase O P v _ (ht v)
  refine ⟨x,y,hx,hy,c,fun v => ⟨hc v,hd v⟩,fun v => ?_⟩
  rw [←he, map_mul,hz]
  have e : π v (matrixCentralTorus _ _ _ _ _ h (t v)) = 1 := by
    rw [MonoidHom.comp_apply,dual_center]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [e,mul_one]

end SelmerRank.HigherSiegel
