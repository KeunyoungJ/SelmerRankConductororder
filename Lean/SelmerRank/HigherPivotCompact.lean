import SelmerRank.HigherPivotLift

/-! Compactness of the fixed-pivot archimedean window and its
neighborhood property at the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Matrix Set Topology Filter
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open WeilPairAction
variable {F N G : Type} [NormedField F] [ProperSpace F] [Group N] [Group G]
    [TopologicalSpace N] [TopologicalSpace G] [IsTopologicalGroup G]
    {m n k d : ℕ} (C : Chart F N G m n k d) (i : Fin n)

def localPivot (g : G) : Prop :=
  ∃ u : N, (C.project u)⁻¹ = g ∧ (∀ j l, ‖C.span u j l‖ ≤ 2) ∧
    (∀ j l, ‖C.quad u j l‖ ≤ 2) ∧ 1/2 ≤ ‖C.quad u i i‖

def pivotBox (k : ℕ) : Set (Mat m F × Mat n F) :=
  {x | x.1.det * x.2.det ^ k = 1 ∧ (∀ j l, ‖x.1 j l‖ ≤ 2) ∧
    (∀ j l, ‖x.2 j l‖ ≤ 2) ∧ 1/2 ≤ ‖x.2 i i‖}

theorem matrix_box (s : ℕ) : IsCompact {x : Mat s F | ∀ j l, ‖x j l‖ ≤ 2} := by
  let A := Set.pi Set.univ (fun _ : Fin s => Set.pi Set.univ (fun _ : Fin s => Metric.closedBall (0:F) 2))
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have he : {x : Mat s F | ∀ j l, ‖x j l‖ ≤ 2} = Matrix.of '' A := by
    ext x
    constructor
    · intro h
      exact ⟨fun j l => x j l,fun j _ l _ => by rw [Metric.mem_closedBall,dist_zero_right]; exact h j l,rfl⟩
    · rintro ⟨x,h,rfl⟩ j l
      exact (dist_zero_right (x j l)) ▸ Metric.mem_closedBall.mp (h j (mem_univ _) l (mem_univ _))
  rw [he]
  exact hA.image (continuous_matrix fun j l => (continuous_apply l).comp (continuous_apply j))

theorem pivot_box_compact : IsCompact (pivotBox (F:=F) (m:=m) i k) := by
  have hc : IsClosed {x : Mat m F × Mat n F | x.1.det * x.2.det^k = 1 ∧ 1/2 ≤ ‖x.2 i i‖} :=
    (isClosed_eq (continuous_fst.matrix_det.mul (continuous_snd.matrix_det.pow _)) continuous_const).inter
      (isClosed_le continuous_const (((continuous_apply i).comp ((continuous_apply i).comp continuous_snd)).norm))
  have h := ((matrix_box (F:=F) m).prod (matrix_box (F:=F) n)).inter_right hc
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨⟨hx.2.1,hx.2.2.1⟩,hx.1,hx.2.2.2⟩,fun hx => ⟨hx.2.1,hx.1.1,hx.1.2,hx.2.2⟩⟩


def pivotPoint (z : pivotBox (F:=F) (m:=m) i k) : N := (C.lift _ _ z.property.1).choose

omit [ProperSpace F] [TopologicalSpace N] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem pivot_point (z : pivotBox (F:=F) (m:=m) i k) :
    C.span (pivotPoint C i z) = z.val.1 ∧ C.quad (pivotPoint C i z) = z.val.2 :=
  (C.lift _ _ z.property.1).choose_spec

theorem pivot_compact (h : Continuous (pivotPoint C i)) (hP : Continuous C.project) :
    IsCompact {g | localPivot C i g} := by
  let f := fun z => (C.project (pivotPoint C i z))⁻¹
  let : CompactSpace (pivotBox (F:=F) (m:=m) i k) :=
    isCompact_iff_compactSpace.mp (pivot_box_compact i)
  have he : {g | localPivot C i g} = range f := by
    ext g
    constructor
    · rintro ⟨u,rfl,ha,hb,hp⟩
      let z : pivotBox (F:=F) (m:=m) i k := ⟨(C.span u,C.quad u),C.character u,ha,hb,hp⟩
      have hz : pivotPoint C i z = u := C.ext _ _ (pivot_point C i z).1 (pivot_point C i z).2
      exact ⟨z,by dsimp only [f]; rw [hz]⟩
    · rintro ⟨z,rfl⟩
      refine ⟨pivotPoint C i z,rfl,?_,?_,?_⟩
      · rw [(pivot_point C i z).1]
        exact z.property.2.1
      · rw [(pivot_point C i z).2]
        exact z.property.2.2.1
      · rw [(pivot_point C i z).2]
        exact z.property.2.2.2
  rw [he]
  exact isCompact_range (hP.comp h).inv


omit [ProperSpace F] in
theorem pivot_nhds (hA : Continuous C.span) (hB : Continuous C.quad) (hP : IsOpenMap C.project) :
    {g | localPivot C i g} ∈ 𝓝 (1:G) := by
  have ha : ∀ᶠ u in 𝓝 (1:N), ∀ j l, ‖C.span u j l‖ ≤ 2 := by
    refine (eventually_all.mpr fun j => eventually_all.mpr fun l => ?_)
    have hc := (((continuous_apply l).comp ((continuous_apply j).comp hA)).norm).continuousAt (x:=1)
    exact (hc.eventually (gt_mem_nhds (by change ‖C.span 1 j l‖ < (2:ℝ); rw [map_one,Matrix.one_apply]; split <;> norm_num))).mono (fun _ h => le_of_lt h)
  have hb : ∀ᶠ u in 𝓝 (1:N), ∀ j l, ‖C.quad u j l‖ ≤ 2 := by
    refine (eventually_all.mpr fun j => eventually_all.mpr fun l => ?_)
    have hc := (((continuous_apply l).comp ((continuous_apply j).comp hB)).norm).continuousAt (x:=1)
    exact (hc.eventually (gt_mem_nhds (by change ‖C.quad 1 j l‖ < (2:ℝ); rw [map_one,Matrix.one_apply]; split <;> norm_num))).mono (fun _ h => le_of_lt h)
  have hp : ∀ᶠ u in 𝓝 (1:N), 1/2 ≤ ‖C.quad u i i‖ := by
    have hc := (((continuous_apply i).comp ((continuous_apply i).comp hB)).norm).continuousAt (x:=1)
    exact (hc.eventually (lt_mem_nhds (by change (1/2:ℝ) < ‖C.quad 1 i i‖; rw [map_one,Matrix.one_apply,ite_eq_left rfl]; norm_num))).mono (fun _ h => le_of_lt h)
  have h := (ha.and (hb.and hp))
  have he := hP.image_mem_nhds h
  rw [map_one] at he
  have h' : ∀ᶠ g : G in 𝓝 1, g⁻¹ ∈ C.project '' {u | (∀ j l, ‖C.span u j l‖ ≤ 2) ∧
      (∀ j l, ‖C.quad u j l‖ ≤ 2) ∧ 1/2 ≤ ‖C.quad u i i‖} :=
    continuous_inv.continuousAt.preimage_mem_nhds (by rw [inv_one]; exact he)
  filter_upwards [h'] with g hg
  obtain ⟨u,⟨hu,hv,hw⟩,he⟩ := hg
  exact ⟨u,by rw [he,inv_inv],hu,hv,hw⟩


omit [ProperSpace F] in
theorem pivot_gl {X : Type} [TopologicalSpace X] {s : ℕ}
    (f : X → GL (Fin s) F) (h : Continuous (fun z => (f z).val)) : Continuous f := by
  apply Units.continuous_iff.mpr
  refine ⟨h,?_⟩
  simp_rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
  exact (h.matrix_det.inv₀ (fun z => (f z).det_ne_zero)).smul h.matrix_adjugate

section Arch
variable {K : Type} [Field K] [NumberField K]
    {N G : InfinitePlace K → Type} [∀ v, Group (N v)] [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (N v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    (C : ∀ v, Chart v.Completion (N v) (G v) m n k d)
attribute [local instance] QuarticPGLChart.completionNormed QuarticArchChart.completionProper
  QuarticArchChart.completionCharZero

theorem pivot_window (h : ∀ v, Continuous (pivotPoint (C v) i)) (hP : ∀ v, Continuous (C v).project)
    (hA : ∀ v, Continuous (C v).span) (hB : ∀ v, Continuous (C v).quad)
    (hopen : ∀ v, IsOpenMap (C v).project) :
    IsCompact (pivotWindow C i) ∧ pivotWindow C i ∈ 𝓝 1 := by
  have he : pivotWindow C i = Set.pi Set.univ (fun v => {g | localPivot (C v) i g}) := by
    ext g
    rw [window_mem]
    simp [Set.mem_pi,localPivot]
  rw [he]
  refine ⟨isCompact_univ_pi (fun v => pivot_compact _ _ (h v) (hP v)),?_⟩
  have hh : ∀ᶠ g : Arch G in 𝓝 1, ∀ v, localPivot (C v) i (g v) :=
    eventually_all.mpr (fun v => (continuous_apply v).continuousAt (x:=(1:Arch G)) |>.preimage_mem_nhds
      (pivot_nhds _ i (hA v) (hB v) (hopen v)))
  filter_upwards [hh] with g hg
  exact fun v _ => hg v

end Arch


section Concrete
attribute [local instance] QuarticPGLChart.completionNormed QuarticArchChart.completionProper
  QuarticArchChart.completionCharZero
variable {K : Type} [Field K] [NumberField K]

theorem pivot_four :
    IsCompact (pivotWindow (K:=K) (fun v => four v.Completion) 0) ∧
      pivotWindow (K:=K) (fun v => four v.Completion) 0 ∈ 𝓝 1 := by
  refine pivot_window _ _ (fun v => ?_) (fun _ => QuotientGroup.continuous_mk)
    (fun _ => Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val))
    (fun _ => Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))
    (fun _ => QuotientGroup.isOpenMap_coe)
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  refine (pivot_gl _ ?_).prodMk (pivot_gl _ ?_)
  · exact continuous_subtype_val.fst.congr (fun z => (pivot_point (four v.Completion) 0 z).1.symm)
  · exact continuous_subtype_val.snd.congr (fun z => (pivot_point (four v.Completion) 0 z).2.symm)

theorem pivot_five :
    IsCompact (pivotWindow (K:=K) (fun v => five v.Completion) 0) ∧
      pivotWindow (K:=K) (fun v => five v.Completion) 0 ∈ 𝓝 1 := by
  refine pivot_window _ _ (fun v => ?_) (fun _ => QuotientGroup.continuous_mk)
    (fun _ => Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))
    (fun _ => Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val))
    (fun _ => QuotientGroup.isOpenMap_coe)
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  refine (pivot_gl _ ?_).prodMk (pivot_gl _ ?_)
  · exact continuous_subtype_val.snd.congr (fun z => (pivot_point (five v.Completion) 0 z).2.symm)
  · exact continuous_subtype_val.fst.congr (fun z => (pivot_point (five v.Completion) 0 z).1.symm)

end Concrete
end SelmerRank.HigherSiegel
