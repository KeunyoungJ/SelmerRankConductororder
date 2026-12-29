import SelmerRank.CubicParabolic
import SelmerRank.CubicChartLinear
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {F : Type} [Field F]

def act (g : (PGL(Fin 3,F))ᵐᵒᵖ) (f : TernaryCubic F) : TernaryCubic F :=
  f.transform (ProjGenLinGroup.mk_surjective g.unop).choose.val

theorem act_mk (G : GL (Fin 3) F) (f : TernaryCubic F) :
    act (op (ProjGenLinGroup.mk G)) f = f.transform G.val := by
  let B := (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk G)).choose
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp
    (ProjGenLinGroup.mk_surjective (ProjGenLinGroup.mk G)).choose_spec
  have hs : (GeneralLinearGroup.scalar (Fin 3) u).val =
      (u:F) • (1 : Matrix (Fin 3) (Fin 3) F) := by
    ext i j
    simp [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  change f.transform B.val = _
  rw [←hu,Units.val_mul,← TernaryCubic.transform_mul,hs,
    TernaryCubic.transform_scalar _ _ u.ne_zero]

theorem act_mul (g h : (PGL(Fin 3,F))ᵐᵒᵖ) (f : TernaryCubic F) :
    act (g*h) f = act g (act h f) := by
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective g.unop
  obtain ⟨H,hH⟩ := ProjGenLinGroup.mk_surjective h.unop
  rw [← show op (ProjGenLinGroup.mk G) = g from unop_injective hG,
    ← show op (ProjGenLinGroup.mk H) = h from unop_injective hH,
    ←op_mul,←map_mul,act_mk,act_mk,act_mk,Units.val_mul,TernaryCubic.transform_mul]

theorem transform_coordinates (A : Matrix (Fin 3) (Fin 3) F) (f : TernaryCubic F) (i : Fin 10) :
    (f.transform A).coordinates i = A.det⁻¹ * (cubicActionMatrix A *ᵥ f.coordinates) i := by
  change (MvPolynomial.C A.det⁻¹ * matrixSubstitution A f.val).coeff
    (cubicCoefficientMonomial i) = _
  have h := congrArg Subtype.val (TernaryCubic.ofCoordinates_coordinates f)
  rw [MvPolynomial.coeff_C_mul,cubicActionMatrix_mulVec]
  change _ = A.det⁻¹ * (matrixSubstitution A (TernaryCubic.ofCoordinates f.coordinates).val).coeff _
  rw [h]

theorem transform_expansion (A : Matrix (Fin 3) (Fin 3) F) (f : TernaryCubic F) (i : Fin 10) :
    (f.transform A).coordinates i = ∑ j,
      ((TernaryCubic.ofCoordinates (Pi.single j 1)).transform A).coordinates i * f.coordinates j := by
  simp only [transform_coordinates,TernaryCubic.coordinates_ofCoordinates,Matrix.mulVec_single_one,Matrix.col_apply]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem act_expansion (g : (PGL(Fin 3,F))ᵐᵒᵖ) (f : TernaryCubic F) (i : Fin 10) :
    (act g f).coordinates i = ∑ j,
      (act g (TernaryCubic.ofCoordinates (Pi.single j 1))).coordinates i * f.coordinates j :=
  transform_expansion _ _ _

theorem actionMatrix_continuous [TopologicalSpace F] [IsTopologicalRing F] (i j : Fin 10) :
    Continuous (fun A : GL (Fin 3) F => cubicActionMatrix A.val i j) := by
  let X : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) F) :=
    fun k l => MvPolynomial.X (k,l)
  let b : GL (Fin 3) F → (Fin 3 × Fin 3) → F := fun A kl => A.val kl.1 kl.2
  have hb : Continuous b := by
    apply continuous_pi
    intro kl
    exact (continuous_apply kl.2).comp ((continuous_apply kl.1).comp
      (show Continuous (fun A : GL (Fin 3) F => (A.val : Fin 3 → Fin 3 → F)) from Units.continuous_val))
  refine ((MvPolynomial.continuous_eval (cubicActionMatrix X i j)).comp hb).congr ?_
  intro A
  have he : X.map (MvPolynomial.eval (b A))=A.val := by
    ext k l
    change MvPolynomial.eval (b A) (MvPolynomial.X (k,l)) = A.val k l
    rw [MvPolynomial.eval_X]
  exact congrFun (congrFun ((cubicActionMatrix_map (MvPolynomial.eval (b A)) X).trans
    (congrArg cubicActionMatrix he)) i) j

theorem act_continuous_fixed [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F] (f : TernaryCubic F) :
    Continuous (fun g : (PGL(Fin 3,F))ᵐᵒᵖ => (act g f).coordinates) := by
  suffices hc : Continuous (fun g : PGL(Fin 3,F) => (act (op g) f).coordinates) from
    hc.comp opHomeomorph.symm.continuous
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  change Continuous (fun A : GL (Fin 3) F => (act (op (ProjGenLinGroup.mk A)) f).coordinates)
  apply continuous_pi
  intro i
  simp only [act_mk,transform_coordinates,Matrix.mulVec,dotProduct]
  have hd : Continuous (fun A : GL (Fin 3) F => A.val.det) := Units.continuous_val.matrix_det
  exact (hd.inv₀ (fun A => A.det_ne_zero)).mul (continuous_finsetSum _ fun j _ =>
    (actionMatrix_continuous i j).mul continuous_const)




theorem map_transform {E : Type} [Field E] (φ : F →+* E)
    (A : Matrix (Fin 3) (Fin 3) F) (f : TernaryCubic F) :
    TernaryCubic.ofCoordinates (fun i => φ ((f.transform A).coordinates i)) =
    (TernaryCubic.ofCoordinates (fun i => φ (f.coordinates i))).transform (A.map φ) := by
  apply_fun TernaryCubic.coordinates
  · funext i
    rw [TernaryCubic.coordinates_ofCoordinates,transform_coordinates,transform_coordinates,
      TernaryCubic.coordinates_ofCoordinates,map_mul,map_inv₀,RingHom.map_det]
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,←cubicActionMatrix_map,Matrix.map_apply]
    rfl
  · exact Function.LeftInverse.injective TernaryCubic.ofCoordinates_coordinates

variable {K : Type} [Field K] [NumberField K]

abbrev ArchSpace (K : Type) [Field K] := ∀ v : InfinitePlace K, TernaryCubic v.Completion

def archAct (g : CubicArchGroup K) (f : ArchSpace K) : ArchSpace K := fun v => act (g v) (f v)

omit [NumberField K] in
theorem archAct_mul (g h : CubicArchGroup K) (f : ArchSpace K) :
    archAct (g*h) f = archAct g (archAct h f) := funext fun _ => act_mul _ _ _

def archEmbed (f : TernaryCubic K) : ArchSpace K := fun v =>
  TernaryCubic.ofCoordinates (fun i => algebraMap K v.Completion (f.coordinates i))

def rationalElement (A : GL (Fin 3) K) : CubicArchGroup K := fun v =>
  op (ProjGenLinGroup.mk (GeneralLinearGroup.map (algebraMap K v.Completion) A))

omit [NumberField K] in
theorem archEmbed_transform (A : GL (Fin 3) K) (f : TernaryCubic K) :
    archEmbed (f.transform A.val) = archAct (rationalElement A) (archEmbed f) := by
  funext v
  rw [archAct,rationalElement,act_mk]
  exact map_transform _ _ _

omit [NumberField K] in
theorem torus_coordinates (i j : ℕ) (f : ArchSpace K) (v : InfinitePlace K) (l : Fin 10) :
    ‖((archAct (torus i j) f) v).coordinates l‖ =
      ‖(f v).coordinates l‖ * cubicSplitWeight (4^i) (4^j) l := by
  rw [archAct,torus,splitPGL,act_mk]
  change ‖((f v).transform (diagonal ![1,(scale v i).val,(scale v i).val*(scale v j).val])).coordinates l‖ = _
  rw [cubicSplitWeight_transform,scale_val,scale_val,quarticArchReal_norm,quarticArchReal_norm,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]

def basisImage (g : CubicArchGroup K) (v : InfinitePlace K) (j : Fin 10) : Fin 10 → v.Completion :=
  (act (g v) (TernaryCubic.ofCoordinates (Pi.single j 1))).coordinates

omit [NumberField K] in
theorem basisImage_continuous : Continuous (basisImage (K:=K)) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro j
  exact (act_continuous_fixed (TernaryCubic.ofCoordinates (Pi.single j 1))).comp (continuous_apply v)

theorem archCompact_bound (W : Set (CubicArchGroup K)) (hW : IsCompact W) :
    ∃ C : ℝ, 0 < C ∧ ∀ g ∈ W, ∀ (r : ArchSpace K) (D : ℝ),
      (∀ v i, ‖(r v).coordinates i‖ ≤ D) → ∀ v i, ‖((archAct g r) v).coordinates i‖ ≤ C*D := by
  obtain ⟨B,hB⟩ := hW.exists_bound_of_continuousOn basisImage_continuous.continuousOn
  let A := max 1 B
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨10*A,by positivity,?_⟩
  intro g hg r D hD v i
  rw [archAct,act_expansion]
  calc
    _ ≤ ∑ j, ‖basisImage g v j i * (r v).coordinates j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 10, A*D := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      refine mul_le_mul ?_ (hD v j) (norm_nonneg _) hA.le
      exact (norm_le_pi_norm (basisImage g v j) i).trans
        ((norm_le_pi_norm (basisImage g v) j).trans
          ((norm_le_pi_norm (basisImage g) v).trans ((hB g hg).trans (le_max_right 1 _))))
    _ = _ := by simp [mul_assoc]

end SelmerRank.CubicSiegel


