import SelmerRank.HigherWeilCoordinates
import SelmerRank.HigherWeilClasses
import SelmerRank.HigherWeilLattice

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite (IdealUnit first one_mem_first VecMem Arrow Ideals)
open SelmerRank.CubicWeilArch (archGauge arch_regular)
open SelmerRank.CubicWeilUnfold (Arch Regular right right_mul right_one right_preserving)
open SelmerRank.QuarticArchChart
open SelmerRank.QuarticPoint SelmerRank.CubicPoint
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilUnfold
open HigherWeilMarked HigherWeilClasses HigherWeilFinite HigherWeilArch

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

abbrev Src (n : ℕ) (K : Type) [Field K] [NumberField K] :=
  Q (n+1) K × HigherWeilLattice.RationalVectors (n+1) K

abbrev Dst (n : ℕ) (K : Type) [Field K] [NumberField K] := IntegralContent K × Q n K

def source (a : Src n K) := A a.1
def target (b : Dst n K) := split (first b.1) (A b.2)
def Rel (a : Src n K) (b : Dst n K) (g : GL (Fin (n+1)) K) :=
  Arrow (source a) (target b) g ∧ g.val *ᵥ e₁ K = a.2.val

def src (a : Src n K) : Set (Arch (n+1) K) :=
  {G | VecMem (source a) a.2.val ∧ G ∈ D a.1}

def dst (b : Dst n K) : Set (Arch (n+1) K) :=
  {G | PivotOK G ∧ mixedRow (decompose G) ∈ rowDomain (first b.1) (A b.2) ∧
    lower (decompose G) ∈ D b.2}

omit [NeZero n] in
theorem src_measurable (a : Src n K) : MeasurableSet (src a) :=
  (MeasurableSet.const _).inter (D_measurable _)

theorem dst_measurable (b : Dst n K) : MeasurableSet (dst b) :=
  pivotOK_measurable.inter
    (((rowDomain_measurable _ _).preimage (mixedRow_measurable.comp decompose_measurable)).inter
      ((D_measurable _).preimage (lower_measurable.comp decompose_measurable)))

theorem dst_join (b : Dst n K) :
    ∀ᵐ w ∂archSourceMeasure n K, assemble w ∈ dst b ↔
      mixedRow w ∈ rowDomain (first b.1) (A b.2) ∧ lower w ∈ D b.2 := by
  filter_upwards [first_ae] with w hw
  rw [dst,mem_ofPred_eq,decompose_assemble hw,and_iff_right (show PivotOK (assemble w) from
    fun v => (join_first (w v) 0).trans_ne (hw v))]

omit [NumberField K] in
theorem lower_regular {G : Arch (n+1) K} (hG : Regular G) (hp : PivotOK G) :
    Regular (lower (decompose G)) := by
  intro v
  change (Matrix.of (decompose G v).2.2).det ≠ 0
  have hh := HigherWeilArch.join_det (decompose G v).1 (hp v) (decompose G v).2
  change (Matrix.of (assemble (decompose G) v)).det = _ at hh
  rw [assemble_decompose hp] at hh
  exact hh.symm.trans_ne (hG v)

omit [NeZero n] in
theorem target_admits (b : Dst n K) : VecMem (target b) (e₁ K) :=
  (vecMem_e₁ _ _).mpr (one_mem_first _)

omit [NeZero n] in
theorem Rel.admits {a : Src n K} {b : Dst n K} {g : GL (Fin (n+1)) K} (h : Rel a b g) :
    VecMem (source a) a.2.val := by
  rw [← h.2]
  exact h.1.1.mulVec (target_admits b)

omit [NeZero n] in
theorem rel_exists (a : Src n K) (ha : VecMem (source a) a.2.val) :
    ∃ (b : Dst n K) (g : GL (Fin (n+1)) K), Rel a b g := by
  obtain ⟨J,L,g,hg,he⟩ := marked_reduce (source a) a.2.val a.2.property ha
  obtain ⟨q,h,hh⟩ := cover L
  refine ⟨(J,q),g*HigherWeilMarked.block 0 h,hg.mul (lower_arrow hh),?_⟩
  rw [Units.val_mul,← Matrix.mulVec_mulVec,block_e₁,he]

omit [NeZero n] in
theorem e₁_ne_zero (K : Type) [Field K] : e₁ (n:=n) K ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 0 : (1:K) = 0)

/-- At a point with regular lower coordinates, first reduce the lower matrix
and then the translated row. The lower reduction fixes the column e₁. -/
theorem dst_cover
    (b : Dst n K) {G : Arch (n+1) K} (hp : PivotOK G) (hG : Regular (lower (decompose G))) :
    ∃ (b' : Dst n K) (g : GL (Fin (n+1)) K), Arrow (target b) (target b') g ∧
      g.val *ᵥ e₁ K = e₁ K ∧ right g G ∈ dst b' := by
  obtain ⟨J,q⟩ := b
  obtain ⟨⟨d,h⟩,⟨hh,hB⟩,_⟩ := exact_selector (A q) _ hG
  let g := HigherWeilMarked.block 0 h
  let T := right g G
  have ht : PivotOK T := pivot_right_block hp 0 h
  have hl : lower (decompose T) ∈ D d := by
    unfold T g
    rw [lower_right_block hp]
    exact hB
  obtain ⟨r,⟨hr,hu⟩,_⟩ :=
    rowDomain_exact (first J) (A d) (mixedRow (decompose T))
  have ha : Arrow (target (J,d)) (target (J,d)) (HigherWeilMarked.block r 1) :=
    (arrow_block_iff _ _ _ _ _ _).mpr ⟨rfl,hr,Arrow.one _⟩
  refine ⟨(J,d),g*HigherWeilMarked.block r 1,(lower_arrow hh).mul ha,?_,?_⟩
  · rw [Units.val_mul,← Matrix.mulVec_mulVec,block_e₁,block_e₁]
  · rw [← right_mul]
    refine ⟨pivot_right_block ht r 1,?_,?_⟩
    · rw [row_right_shear ht]
      exact hu
    · rw [lower_right_block ht,right_one]
      exact hl

theorem dst_unique {b b' : Dst n K}
    {G : Arch (n+1) K} {g : GL (Fin (n+1)) K} (hg : Arrow (target b) (target b') g)
    (he : g.val *ᵥ e₁ K = e₁ K) (hx : G ∈ dst b) (hy : right g G ∈ dst b') :
    b = b' ∧ g = 1 := by
  obtain ⟨J,q⟩ := b
  obtain ⟨J',q'⟩ := b'
  obtain ⟨rfl,r,h,rfl,hr,hh⟩ := (marked_arrow_iff J J' (A q) (A q') g).mp ⟨hg,he⟩
  have hl : right h (lower (decompose G)) ∈ D q' := by
    rw [← lower_right_block hx.1 r]
    exact hy.2.2
  have hu' : (q',h) = (q,1) := (exact_selector (A q) _ (D_regular q hx.2.2)).unique
    (show Arrow (A q) (A q') h ∧ right h (lower (decompose G)) ∈ D q' from ⟨hh,hl⟩)
    (show Arrow (A q) (A q) 1 ∧ right 1 (lower (decompose G)) ∈ D q from ⟨Arrow.one _,by rw [right_one]; exact hx.2.2⟩)
  obtain ⟨hq,hh'⟩ := Prod.mk.inj hu'
  subst q' h
  have hu := rowDomain_exact (first J) (A q) (mixedRow (decompose G))
  have hv := hy.2.1
  rw [row_right_shear hx.1] at hv
  have hr' : r = 0 := hu.unique ⟨hr,hv⟩ ⟨fun _ => FractionalIdeal.zero_mem _,by
    simpa only [Pi.zero_apply,map_zero,zero_add] using hx.2.1⟩
  rw [hr',HigherWeilMarked.block_one]
  exact ⟨rfl,rfl⟩

omit [NeZero n] in
theorem src_unique {a a' : Src n K}
    {G : Arch (n+1) K} {g : GL (Fin (n+1)) K} (hg : Arrow (source a) (source a') g)
    (he : g.val *ᵥ a'.2.val = a.2.val) (hx : G ∈ src a) (hy : right g G ∈ src a') :
    a = a' ∧ g = 1 := by
  obtain ⟨q,x⟩ := a
  obtain ⟨q',x'⟩ := a'
  have hu : (q',g) = (q,1) := (exact_selector (A q) _ (D_regular q hx.2)).unique
    (show Arrow (A q) (A q') g ∧ right g G ∈ D q' from ⟨hg,hy.2⟩)
    (show Arrow (A q) (A q) 1 ∧ right 1 G ∈ D q from ⟨Arrow.one _,by rw [right_one]; exact hx.2⟩)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
  change (1 : GL (Fin (n+1)) K).val *ᵥ x'.val = x.val at he
  rw [Units.val_one,Matrix.one_mulVec] at he
  have : x' = x := Subtype.ext he
  exact ⟨by rw [this],rfl⟩

theorem forward_exact (a : Src n K)
    (ha : VecMem (source a) a.2.val) :
    ∀ᵐ G ∂archGauge K (n+1), ∃! p : Dst n K × GL (Fin (n+1)) K,
      Rel a p.1 p.2 ∧ right p.2 G ∈ dst p.1 := by
  obtain ⟨b,g,hg⟩ := rel_exists a ha
  filter_upwards [(right_preserving g).quasiMeasurePreserving.ae (arch_regular (n+1) 0)] with G hG
  have hp : PivotOK (right g G) := fun v => (hG v).2
  have hr' := lower_regular (fun v => (hG v).1) hp
  obtain ⟨b',h,hh,he,hd⟩ := dst_cover b hp hr'
  rw [right_mul] at hd
  have hr : Rel a b' (g*h) := ⟨hg.1.mul hh,by
    rw [Units.val_mul,← Matrix.mulVec_mulVec,he,hg.2]⟩
  refine ⟨(b',g*h),⟨hr,hd⟩,?_⟩
  rintro ⟨b'',k⟩ ⟨hk,hd'⟩
  have hu : (k⁻¹ * (g*h)).val *ᵥ e₁ K = e₁ K := by
    rw [Units.val_mul,← Matrix.mulVec_mulVec,hr.2,← hk.2,Matrix.mulVec_mulVec,
      ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec]
  have hv : right (k⁻¹ * (g*h)) (right k G) ∈ dst b' := by
    rw [right_mul,mul_inv_cancel_left]
    exact hd
  obtain ⟨hb,hk'⟩ := dst_unique (hk.1.inv.mul hr.1) hu hd' hv
  exact Prod.ext hb (inv_mul_eq_one.mp hk')

omit [NeZero n] in
theorem backward_exact (b : Dst n K) :
    ∀ᵐ G ∂archGauge K (n+1), ∃! p : Src n K × GL (Fin (n+1)) K,
      Rel p.1 b p.2 ∧ right p.2⁻¹ G ∈ src p.1 := by
  filter_upwards [arch_regular (n+1) 0] with G hG
  obtain ⟨⟨d,h⟩,⟨hh,hd⟩,_⟩ := exact_selector (target b) G (fun v => (hG v).1)
  let u := h⁻¹
  let z := u.val *ᵥ e₁ K
  have hz : z ≠ 0 := by
    intro hz
    have he := congrArg (fun y => (u⁻¹).val *ᵥ y) hz
    change (u⁻¹).val *ᵥ (u.val *ᵥ e₁ K) = (u⁻¹).val *ᵥ 0 at he
    rw [Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec,
      Matrix.mulVec_zero] at he
    exact e₁_ne_zero (n:=n) K he
  let a : Src n K := (d,⟨z,hz⟩)
  have hr : Rel a b u := ⟨hh.inv,rfl⟩
  have hs : right u⁻¹ G ∈ src a := ⟨hr.admits,by unfold u; rw [inv_inv]; exact hd⟩
  refine ⟨(a,u),⟨hr,hs⟩,?_⟩
  rintro ⟨a',k⟩ ⟨hk,hd'⟩
  have hu : (k*u⁻¹).val *ᵥ a.2.val = a'.2.val := by
    rw [← hr.2,Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel_right,hk.2]
  have hv : right (k*u⁻¹) (right k⁻¹ G) ∈ src a := by
    rw [right_mul,inv_mul_cancel_left]
    exact hs
  obtain ⟨ha,hk'⟩ := src_unique (hk.1.mul hr.1.inv) hu hd' hv
  exact Prod.ext ha (mul_inv_eq_one.mp hk')

end SelmerRank.HigherWeilUnfold
