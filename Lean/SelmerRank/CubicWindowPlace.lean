import SelmerRank.CubicArchGraph

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open scoped Classical NumberField MatrixGroups Topology Pointwise Matrix.Norms.Elementwise

namespace SelmerRank.CubicPoint
variable {F : Type} [NormedField F]
abbrev Mat3 (F : Type) := Matrix (Fin 3) (Fin 3) F

def cubicWindowBox (d : ℝ) (M : Mat3 F) : Prop :=
  M 2 2 = 1 ∧ ∀ i j, ‖M i j - (1 : Mat3 F) i j‖ ≤ d

def cubicWindowPair (d : ℝ) (M N : Mat3 F) : Prop :=
  cubicWindowBox d M ∧ cubicWindowBox d N ∧
  M*N = (M*N) 2 2 • (1 : Mat3 F) ∧ N*M = (N*M) 2 2 • (1 : Mat3 F)

def cubicWindowPlace (F : Type) [NormedField F] (d : ℝ) : Set (PGL(Fin 3,F))ᵐᵒᵖ :=
  {g | ∃ G H : GL (Fin 3) F, cubicWindowPair d G.val H.val ∧ g = op (ProjGenLinGroup.mk G)}

theorem cubicWindowPair_swap {d : ℝ} {M N : Mat3 F} (h : cubicWindowPair d M N) :
    cubicWindowPair d N M := ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem cubicWindowPlace_inv {d : ℝ} {g : (PGL(Fin 3,F))ᵐᵒᵖ} (hg : g ∈ cubicWindowPlace F d) :
    g⁻¹ ∈ cubicWindowPlace F d := by
  obtain ⟨G,H,h,rfl⟩ := hg
  let c := (G.val*H.val) 2 2
  have hc : c ≠ 0 := by
    intro hz
    have he := h.2.2.1
    rw [show (G.val*H.val) 2 2 = 0 from hz,zero_smul] at he
    exact (G*H).det_ne_zero (by rw [Units.val_mul,he]; simp)
  have he : G*H = GeneralLinearGroup.scalar (Fin 3) (Units.mk0 c hc) := by
    apply Units.ext
    rw [Units.val_mul,h.2.2.1]
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,c]
  have hi : ProjGenLinGroup.mk (G*H) = 1 := by
    rw [he,← map_one (ProjGenLinGroup.mk (n:=Fin 3) (R:=F))]
    exact ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨(Units.mk0 c hc)⁻¹,by rw [←map_mul,mul_inv_cancel,map_one]⟩
  rw [map_mul] at hi
  exact ⟨H,G,cubicWindowPair_swap h,by rw [←op_inv,eq_inv_of_mul_eq_one_right hi]⟩

theorem cubicWindowBox_small (F : Type) [NormedField F] :
    ∃ d : ℝ, 0 < d ∧ ∀ M : Mat3 F, cubicWindowBox d M → M.det ≠ 0 := by
  let V := {M : Mat3 F | M.det ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho 1 (by simp [V])
  refine ⟨r/2,by positivity,fun M hM => h ?_⟩
  change dist M 1 < r
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hr)
  exact (Matrix.norm_le_iff (by positivity)).mpr hM.2

theorem cubicWindowBox_closed (d : ℝ) : IsClosed {M : Mat3 F | cubicWindowBox d M} := by
  have hc (i j : Fin 3) : Continuous (fun M : Mat3 F => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  simp only [cubicWindowBox,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_eq (hc _ _) continuous_const).inter (isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_le ((hc i j).sub continuous_const).norm continuous_const)

theorem cubicWindowBox_compact [ProperSpace F] (d : ℝ) :
    IsCompact {M : Mat3 F | cubicWindowBox d M} := by
  have h : IsCompact (Set.pi Set.univ fun i : Fin 3 => Set.pi Set.univ fun j : Fin 3 =>
      Metric.closedBall ((1 : Mat3 F) i j) d) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
  apply h.of_isClosed_subset (cubicWindowBox_closed d)
  intro M hM i _ j _
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hM.2 i j

theorem cubicWindowPlace_compact [ProperSpace F] (d : ℝ)
    (hd' : ∀ M : Mat3 F, cubicWindowBox d M → M.det ≠ 0) :
    IsCompact (cubicWindowPlace F d) := by
  let U := {x : Mat3 F × Mat3 F | cubicWindowPair d x.1 x.2}
  have hU : IsCompact U := by
    have hC : IsCompact ({M : Mat3 F | cubicWindowBox d M} ×ˢ {N : Mat3 F | cubicWindowBox d N}) :=
      (cubicWindowBox_compact d).prod (cubicWindowBox_compact d)
    let V := {x : Mat3 F × Mat3 F | x.1*x.2 = (x.1*x.2) 2 2 • (1 : Mat3 F) ∧
      x.2*x.1 = (x.2*x.1) 2 2 • (1 : Mat3 F)}
    have hV : IsClosed V := by
      have h (f : Mat3 F × Mat3 F → Mat3 F) (hf : Continuous f) :
          IsClosed {x | f x = (f x) 2 2 • (1 : Mat3 F)} :=
        isClosed_eq hf (((continuous_apply 2).comp ((continuous_apply 2).comp hf)).smul continuous_const)
      exact (h _ (continuous_fst.mul continuous_snd)).inter (h _ (continuous_snd.mul continuous_fst))
    have he : U = ({M : Mat3 F | cubicWindowBox d M} ×ˢ {N : Mat3 F | cubicWindowBox d N}) ∩ V := by
      ext x
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [he]
    exact hC.inter_right hV
  let f (x : U) := GeneralLinearGroup.mkOfDetNeZero x.val.1 (hd' _ x.property.1)
  have hc : Continuous f := by
    have hm : Continuous (fun x : U => x.val.1) := continuous_fst.comp continuous_subtype_val
    apply Units.continuous_iff.mpr
    refine ⟨hm,?_⟩
    simp_rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv]
    exact (hm.matrix_det.inv₀ (fun x => hd' _ x.property.1)).smul hm.matrix_adjugate
  let p := fun x : U => op (ProjGenLinGroup.mk (f x))
  have hp : Continuous p := opHomeomorph.continuous.comp
    (QuotientGroup.continuous_mk.comp hc)
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have he : cubicWindowPlace F d = Set.range p := by
    ext g
    constructor
    · rintro ⟨G,H,h,rfl⟩
      refine ⟨⟨(G.val,H.val),h⟩,?_⟩
      exact congrArg (fun x => op (ProjGenLinGroup.mk x)) (Units.ext rfl)
    · rintro ⟨x,rfl⟩
      exact ⟨f x,GeneralLinearGroup.mkOfDetNeZero _ (hd' _ x.property.2.1),x.property,rfl⟩
  rw [he]
  exact isCompact_range hp

theorem cubicWindowPlace_nhds (d : ℝ) (hd : 0 < d) :
    cubicWindowPlace F d ∈ 𝓝 (1 : (PGL(Fin 3,F))ᵐᵒᵖ) := by
  let p : GL (Fin 3) F → (PGL(Fin 3,F))ᵐᵒᵖ := fun g => op (ProjGenLinGroup.mk g)
  have hp : IsOpenMap p := opHomeomorph.isOpenMap.comp projectiveGL_mk_isOpenMap
  let m := fun g : GL (Fin 3) F => g.val 2 2
  let n := fun g : GL (Fin 3) F => (m g)⁻¹ • g.val
  have hc : Continuous m := (continuous_apply 2).comp ((continuous_apply 2).comp (show Continuous (fun g : GL (Fin 3) F => g.val) from Units.continuous_val))
  have h1 : m 1 = 1 := by simp [m]
  have hn : ContinuousAt n 1 :=
    (hc.continuousAt.inv₀ (h1 ▸ one_ne_zero)).smul Units.continuous_val.continuousAt
  have he : n 1 = 1 := by simp [n,h1]
  have h : ∀ᶠ g in 𝓝 (1 : GL (Fin 3) F), m g ≠ 0 ∧ cubicWindowBox d (n g) := by
    have h' := hn (Metric.ball_mem_nhds _ hd)
    rw [he] at h'
    filter_upwards [h',hc.continuousAt.eventually_ne (h1 ▸ one_ne_zero)] with g hg hmg
    refine ⟨hmg,?_,?_⟩
    · exact inv_mul_cancel₀ hmg
    · change n g ∈ Metric.ball 1 d at hg
      rw [Metric.mem_ball,dist_eq_norm] at hg
      exact (Matrix.norm_le_iff hd.le).mp hg.le
  have h' : ∀ᶠ g in 𝓝 (1 : GL (Fin 3) F), m g ≠ 0 ∧ cubicWindowBox d (n g) ∧
      m g⁻¹ ≠ 0 ∧ cubicWindowBox d (n g⁻¹) := by
    have h0 := (continuous_inv.continuousAt (x:= (1 : GL (Fin 3) F))).tendsto
    rw [inv_one] at h0
    exact (h.and (h0.eventually h)).mono (fun _ hh => ⟨hh.1.1,hh.1.2,hh.2⟩)
  have hq := hp.image_mem_nhds h'
  rw [show p 1 = 1 by simp [p]] at hq
  apply Filter.mem_of_superset hq
  rintro _ ⟨g,⟨hg,hbox,hgi,hbox'⟩,rfl⟩
  let a := (Units.mk0 (m g) hg)⁻¹
  let b := (Units.mk0 (m g⁻¹) hgi)⁻¹
  let G := g * GeneralLinearGroup.scalar (Fin 3) a
  let H := g⁻¹ * GeneralLinearGroup.scalar (Fin 3) b
  have hh (u : GL (Fin 3) F) (z : Fˣ) :
      (u * GeneralLinearGroup.scalar (Fin 3) z).val = z.val • u.val := by
    rw [Units.val_mul,show (GeneralLinearGroup.scalar (Fin 3) z).val = z.val • (1 : Mat3 F) by
      ext i j
      simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply],
      mul_smul_comm,Matrix.mul_one]
  have hg' : G.val = n g := hh g a
  have hh' : H.val = n g⁻¹ := hh _ b
  refine ⟨G,H,⟨hg' ▸ hbox,hh' ▸ hbox',?_,?_⟩,?_⟩
  · rw [hg',hh']
    dsimp only [n]
    rw [smul_mul_assoc,mul_smul_comm,show g.val * (g⁻¹).val = 1 from g.val_inv]
    simp [smul_smul]
  · rw [hg',hh']
    dsimp only [n]
    rw [smul_mul_assoc,mul_smul_comm,show (g⁻¹).val * g.val = 1 from g.inv_val]
    simp [smul_smul]
  · exact congrArg op (ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨a,rfl⟩)

end SelmerRank.CubicPoint
