import SelmerRank.HigherOrrLower

/-! A closed entry bound on determinant-one matrices gives a compact
set in the general linear group, including the inverse coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
variable {F : Type} [NormedField F] [ProperSpace F] {n : ℕ}

def specialBox (n : ℕ) (F : Type) [NormedField F] (R : ℝ) :=
  {g : GL (Fin n) F | GeneralLinearGroup.det g = 1 ∧ ∀ i j, ‖g.val i j‖ ≤ R}

theorem special_box_compact (R : ℝ) : IsCompact (specialBox n F R) := by
  let A := Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0:F) R))
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let B := {x : Matrix (Fin n) (Fin n) F | x.det = 1}
  let P := (Matrix.of '' A) ∩ B
  have hP : IsCompact P := (hA.image (continuous_matrix fun i j =>
    (continuous_apply j).comp (continuous_apply i))).inter_right
      (isClosed_eq continuous_id.matrix_det continuous_const)
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let f (x : P) : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero x.val (x.property.2.trans_ne one_ne_zero)
  have hf : Continuous f := by
    apply Units.continuous_iff.mpr
    refine ⟨continuous_subtype_val,?_⟩
    simp_rw [GeneralLinearGroup.coe_inv]
    change Continuous (fun x : P => x.val⁻¹)
    simp_rw [Matrix.inv_def,show ∀ x : P, x.val.det = 1 from fun x => x.property.2,
      Ring.inverse_one,one_smul]
    exact continuous_subtype_val.matrix_adjugate
  have e : specialBox n F R = Set.range f := by
    ext g
    constructor
    · rintro ⟨hd,hg⟩
      exact ⟨⟨g.val,⟨⟨fun i j => g.val i j,fun i _ j _ => by
        rw [Metric.mem_closedBall,dist_zero_right]; exact hg i j,rfl⟩,congrArg Units.val hd⟩⟩,Units.ext rfl⟩
    · rintro ⟨⟨x,⟨⟨y,hy,rfl⟩,hd⟩⟩,rfl⟩
      refine ⟨Units.ext hd,fun i j => ?_⟩
      exact (dist_zero_right (y i j)) ▸ Metric.mem_closedBall.mp (hy i (mem_univ _) j (mem_univ _))
  rw [e]
  exact isCompact_range hf

omit [ProperSpace F] in
theorem special_box_bound (S : Set (GL (Fin n) F)) (hS : IsCompact S)
    (h : ∀ g ∈ S, GeneralLinearGroup.det g = 1) :
    ∃ R : ℝ, S ⊆ specialBox n F R := by
  have hc : Continuous (fun g : GL (Fin n) F => fun i j => g.val i j) := by
    have he : Continuous (fun g : GL (Fin n) F => g.val) := Units.continuous_val
    exact continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp
      ((continuous_apply i).comp he)
  obtain ⟨R,hR⟩ := (hS.image hc).isBounded.exists_norm_le
  refine ⟨R,fun g hg => ⟨h g hg,fun i j => ?_⟩⟩
  let f := fun i j => g.val i j
  exact (norm_le_pi_norm (f i) j).trans ((norm_le_pi_norm f i).trans (hR _ ⟨g,hg,rfl⟩))

end SelmerRank.HigherSiegel
