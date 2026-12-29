import SelmerRank.PfaffianWeilTorusMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! The Hausdorff, second countable quotient topology on the local
determinant kernel modulo the scalar torus. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option Elab.async false
noncomputable section
open Matrix NumberField Set MeasureTheory TopologicalSpace
open scoped Classical MatrixGroups NumberField Topology

namespace SelmerRank.PfaffianWeilTopology
open PfaffianWeilGroup

variable {F : Type} [Field F]

def entry (h : Kernel F) (i j : Fin 5) : F := h.val.1.val i j

theorem central_entry (h : Kernel F) (t : Fˣ) (i j : Fin 5) :
    entry (h * central t) i j = entry h i j * t := by
  change (h.val.1 * GeneralLinearGroup.scalar (Fin 5) (t^(1:ℤ))).val i j = _
  rw [zpow_one,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.mul_diagonal]
  rfl

theorem central_first (t : Fˣ) :
    (central t).val.1.val = Matrix.scalar (Fin 5) (t:F) := by
  change (GeneralLinearGroup.scalar (Fin 5) (t^(1:ℤ))).val = _
  rw [zpow_one]
  rfl

theorem central_second (t : Fˣ) :
    (central t).val.2.val = ((t:F)^2)⁻¹ • (1 : Matrix (Fin 5) (Fin 5) F) := by
  change (GeneralLinearGroup.scalar (Fin 5) (t^(-2:ℤ))).val = _
  rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,_root_.zpow_neg,Units.val_inv_eq_inv_val,
    show t^(2:ℤ) = t^2 from zpow_natCast t 2,Units.val_pow_eq_pow_val,Matrix.smul_one_eq_diagonal]

theorem central_iff (h : Kernel F) :
    h ∈ central.range ↔ h.val.1.val = Matrix.scalar (Fin 5) (entry h 0 0) ∧
      (entry h 0 0)^2 • h.val.2.val = 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    have h : entry (central t) 0 0 = (t:F) := by simp [entry,central_first]
    rw [h,central_first,central_second,smul_inv_smul₀ (pow_ne_zero 2 t.ne_zero)]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    have hn : entry h 0 0 ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul] at h₂
      exact zero_ne_one h₂
    let t := Units.mk0 _ hn
    refine ⟨t,Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))⟩
    · change (central t).val.1.val = h.val.1.val
      rw [central_first,h₁]
      rfl
    · change (central t).val.2.val = h.val.2.val
      rw [central_second]
      change ((entry h 0 0)^2)⁻¹ • (1 : Matrix (Fin 5) (Fin 5) F) = _
      rw [← h₂,inv_smul_smul₀ (pow_ne_zero 2 hn)]

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

omit [T2Space F] [IsTopologicalRing F] in
theorem entry_continuous (i j : Fin 5) : Continuous (fun h : Kernel F => entry h i j) := by
  have h : Continuous (fun h : Kernel F => h.val.1.val) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  exact (continuous_apply j).comp ((continuous_apply i).comp h)

theorem closed_center : IsClosed ((central (F:=F)).range : Set (Kernel F)) := by
  have he : ((central (F:=F)).range : Set (Kernel F)) =
      {h | h.val.1.val = Matrix.scalar (Fin 5) (entry h 0 0)} ∩
      {h | (entry h 0 0)^2 • h.val.2.val = 1} := Set.ext central_iff
  rw [he]
  have hc : Continuous (fun h : Kernel F => Matrix.scalar (Fin 5) (entry h 0 0)) := by
    simp only [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
    exact (entry_continuous 0 0).smul continuous_const
  exact (isClosed_eq (Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)) hc).inter
    (isClosed_eq (((entry_continuous 0 0).pow 2).smul
      (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))) continuous_const)

theorem closed_kernel : IsClosed (Kernel F : Set (PairGL F)) := by
  have he : (Kernel F : Set (PairGL F)) =
      {p | p.1.val.det ^ 2 * p.2.val.det = 1} := by
    ext p
    exact Units.ext_iff
  rw [he]
  have h : Continuous (fun g : GL (Fin 5) F => g.val.det) := Units.continuous_val.matrix_det
  exact isClosed_eq (((h.comp continuous_fst).pow 2).mul (h.comp continuous_snd)) continuous_const

instance group_t1 : T1Space (GroupFive F) :=
  QuotientGroup.t1Space_iff.mpr closed_center

instance kernel_local [LocallyCompactSpace F] : LocallyCompactSpace (Kernel F) := by
  let : LocallyCompactSpace (Matrix (Fin 5) (Fin 5) F) := by
    change LocallyCompactSpace (Fin 5 → Fin 5 → F)
    infer_instance
  let : LocallyCompactSpace (GL (Fin 5) F) := by
    change LocallyCompactSpace (Matrix (Fin 5) (Fin 5) F)ˣ
    infer_instance
  exact (closed_kernel (F:=F)).locallyCompactSpace

instance group_local [LocallyCompactSpace F] : LocallyCompactSpace (GroupFive F) := by
  change LocallyCompactSpace (Kernel F ⧸ central.range)
  infer_instance

instance gl_second [SecondCountableTopology F] (m : ℕ) :
    SecondCountableTopology (GL (Fin m) F) := by
  let : SecondCountableTopology (Matrix (Fin m) (Fin m) F) := by
    change SecondCountableTopology (Fin m → Fin m → F)
    infer_instance
  exact PfaffianWeilTorus.units_second_countable (Matrix (Fin m) (Fin m) F)

instance kernel_second [SecondCountableTopology F] : SecondCountableTopology (Kernel F) := by
  let : SecondCountableTopology (GL (Fin 5) F) := gl_second 5
  let : SecondCountableTopology (PairGL F) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance group_second [SecondCountableTopology F] : SecondCountableTopology (GroupFive F) :=
  Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk

instance group_measurable : MeasurableSpace (GroupFive F) := borel _
instance group_borel : BorelSpace (GroupFive F) := ⟨rfl⟩

theorem standard_group (A : Type) [_root_.Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] :
    StandardBorelSpace A := by
  let : UniformSpace A := IsTopologicalGroup.rightUniformSpace A
  let : IsRightUniformGroup A := ⟨rfl⟩
  let : CompleteSpace A := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace A
  let : (_root_.uniformity A).IsCountablyGenerated := by
    rw [IsRightUniformGroup.uniformity_eq]
    infer_instance
  let : IsCompletelyMetrizableSpace A := IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  infer_instance

section Global
open PfaffianWeilAdeles
variable {K : Type} [Field K] [NumberField K]

instance groupF_second : SecondCountableTopology (GroupF K) := by
  let := finitePrime_countable (K:=K)
  exact WeilRestricted.second_countable PfaffianWeilLocal.groupU PfaffianWeilLocal.groupU_open

instance groupF_measurable : MeasurableSpace (GroupF K) := borel _
instance groupF_borel : BorelSpace (GroupF K) := ⟨rfl⟩

instance group_arch_second :
    SecondCountableTopology (∀ v : InfinitePlace K, GroupFive v.Completion) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
    QuarticPGLChart.completionSecondCountable v
  infer_instance

theorem group_borel_global : BorelSpace (PfaffianWeilAdeles.Group K) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
    QuarticPGLChart.completionSecondCountable v
  unfold PfaffianWeilAdeles.Group
  infer_instance

theorem group_standard : StandardBorelSpace (PfaffianWeilAdeles.Group K) := by
  let := group_borel_global (K:=K)
  let (v : InfinitePlace K) : ProperSpace v.Completion := QuarticArchChart.completionProper v
  apply standard_group

end Global

end SelmerRank.PfaffianWeilTopology
