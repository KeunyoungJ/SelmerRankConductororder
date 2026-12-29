import SelmerRank.CubicUnipotent

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set SelmerRank.QuarticPoint
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev CubicArchGroup (K : Type) [Field K] := ∀ v : InfinitePlace K,(PGL(Fin 3,v.Completion))ᵐᵒᵖ

instance cubicArchGroup_measurableSpace : MeasurableSpace (CubicArchGroup K) := borel _
instance cubicArchGroup_borelSpace : BorelSpace (CubicArchGroup K) := ⟨rfl⟩

instance cubicArchGroup_secondCountable : SecondCountableTopology (CubicArchGroup K) := by
  let (v : InfinitePlace K) : SecondCountableTopology v.Completion :=
    (Completion.isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let (v : InfinitePlace K) : SecondCountableTopology (PGL(Fin 3,v.Completion))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  unfold CubicArchGroup
  infer_instance

def cubicArchHaarMeasure (K : Type) [Field K] [NumberField K] : Measure (CubicArchGroup K) :=
  Measure.haar

instance cubicArchHaarMeasure_isHaar : (cubicArchHaarMeasure K).IsHaarMeasure := by
  unfold cubicArchHaarMeasure
  infer_instance

namespace CubicSiegel

abbrev RealCoords (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K) → ℝ

def coords (K : Type) [Field K] [NumberField K] : mixedSpace K ≃L[ℝ] RealCoords K :=
  ((NumberField.mixedEmbedding.stdBasis K).reindex (Fintype.equivFinOfCardEq archCoordinates_index_card)).equivFunL

def lift (v : InfinitePlace K) (x : RealCoords K) : v.Completion :=
  archCompletionOfMixed v ((coords K).symm x)

theorem lift_continuous (v : InfinitePlace K) : Continuous (lift v) := by
  unfold lift archCompletionOfMixed
  split
  · rename_i h
    exact (Completion.isometryEquivRealOfIsReal h).symm.isometry_toFun.continuous.comp
      (((continuous_apply _).comp continuous_fst).comp (coords K).symm.continuous)
  · rename_i h
    exact (Completion.isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp h)).symm.isometry_toFun.continuous.comp
      (((continuous_apply _).comp continuous_snd).comp (coords K).symm.continuous)

theorem lift_sub (v : InfinitePlace K) (x y : RealCoords K) :
    lift v (x-y) = lift v x - lift v y := by
  apply (Completion.extensionEmbedding v).injective
  simp only [lift,map_sub,archCompletionOfMixed_apply]

theorem lift_smul (v : InfinitePlace K) (r : ℝ) (x : RealCoords K) :
    lift v (r • x) = quarticArchReal v r * lift v x := by
  unfold lift archCompletionOfMixed quarticArchReal
  rw [map_smul]
  split
  · simp
  · simp [Complex.real_smul]

def unipotent (x y z : RealCoords K) : CubicArchGroup K :=
  fun v => unip (lift v x) (lift v y) (lift v z)

theorem unipotent_continuous :
    Continuous (fun p : RealCoords K × RealCoords K × RealCoords K =>
      unipotent p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro v
  exact unip_continuous _ _ _ ((lift_continuous v).comp continuous_fst)
    ((lift_continuous v).comp (continuous_fst.comp continuous_snd))
    ((lift_continuous v).comp (continuous_snd.comp continuous_snd))

def scale (v : InfinitePlace K) (i : ℕ) : v.Completionˣ :=
  quarticNonzeroUnit (quarticArchReal v (4^i))

omit [NumberField K] in
theorem scale_val (v : InfinitePlace K) (i : ℕ) : (scale v i).val = quarticArchReal v (4^i) :=
  quarticNonzeroUnit_val ((map_ne_zero_iff _ (quarticArchReal v).injective).mpr (by positivity))

def torus (i j : ℕ) : CubicArchGroup K := fun v => splitPGL (scale v i) (scale v j)

theorem unipotent_contract (i j : ℕ) (x y z : RealCoords K) :
    (torus i j)⁻¹ * unipotent x y z * torus i j =
      unipotent ((4:ℝ)⁻¹^i • x) ((4:ℝ)⁻¹^j • y) ((4:ℝ)⁻¹^(i+j) • z) := by
  funext v
  simp only [Pi.mul_apply,Pi.inv_apply,torus,unipotent,unip_contract,
    Units.val_inv_eq_inv_val,Units.val_mul,scale_val,lift_smul,inv_pow,pow_add,map_inv₀,map_mul,mul_inv]

def mixedEntry (g : CubicArchGroup K) (i j : Fin 3) : mixedSpace K :=
  (fun v => Completion.extensionEmbeddingOfIsReal v.property (entry (g v.val).unop i j),
   fun v => Completion.extensionEmbedding v.val (entry (g v.val).unop i j))

omit [NumberField K] in
theorem mixedEntry_continuous (i j : Fin 3) :
    Continuous (fun g : CubicArchGroup K => mixedEntry g i j) := by
  apply Continuous.prodMk
  · exact continuous_pi fun v => (Completion.isometry_extensionEmbeddingOfIsReal v.property).continuous.comp
      ((entry_continuous i j).comp (opHomeomorph.symm.continuous.comp (continuous_apply v.val)))
  · exact continuous_pi fun v => (Completion.isometry_extensionEmbedding v.val).continuous.comp
      ((entry_continuous i j).comp (opHomeomorph.symm.continuous.comp (continuous_apply v.val)))

theorem coords_mixedEntry (g : CubicArchGroup K) (i j : Fin 3) (x : RealCoords K)
    (h : ∀ v, entry (g v).unop i j = lift v x) : coords K (mixedEntry g i j)=x := by
  suffices he : mixedEntry g i j = (coords K).symm x from by rw [he,(coords K).apply_symm_apply]
  apply Prod.ext
  · funext v
    change Completion.extensionEmbeddingOfIsReal v.property (entry (g v.val).unop i j)=_
    rw [h,lift,archCompletionOfMixed,dite_eq_left v.property]
    exact (Completion.ringEquivRealOfIsReal v.property).apply_symm_apply _
  · funext v
    change Completion.extensionEmbedding v.val (entry (g v.val).unop i j)=_
    rw [h,lift,archCompletionOfMixed,dite_eq_right (not_isReal_iff_isComplex.mpr v.property)]
    exact (Completion.ringEquivComplexOfIsComplex v.property).apply_symm_apply _


theorem unipotent_separation (L : Set (CubicArchGroup K)) (hL : IsCompact L) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y z x' y' z' : RealCoords K,
      (unipotent x y z)⁻¹ * unipotent x' y' z' ∈ L →
        (∀ k, |x k-x' k| ≤ R) ∧ (∀ k, |y k-y' k| ≤ R) ∧
        (x=x' → y=y' → ∀ k, |z k-z' k| ≤ R) := by
  let f := fun g : CubicArchGroup K => fun i j => coords K (mixedEntry g i j)
  have hf : Continuous f := continuous_pi fun i => continuous_pi fun j =>
    (coords K).continuous.comp (mixedEntry_continuous i j)
  obtain ⟨R,hR⟩ := hL.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 R,le_max_left _ _,?_⟩
  intro x y z x' y' z' hg
  let g := (unipotent x y z)⁻¹ * unipotent x' y' z'
  have hh (i j : Fin 3) (p q : RealCoords K) (he : ∀ v, entry (g v).unop i j = lift v (q-p)) :
      ∀ k, |p k-q k| ≤ max 0 R := by
    intro k
    have hb := (norm_le_pi_norm (f g i j) k).trans ((norm_le_pi_norm (f g i) j).trans
      ((norm_le_pi_norm (f g) i).trans ((hR g hg).trans (le_max_right 0 R))))
    change ‖coords K (mixedEntry g i j) k‖ ≤ _ at hb
    rw [coords_mixedEntry _ _ _ _ he,Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm] at hb
    exact hb
  have hu (v : InfinitePlace K) : g v =
      unip (lift v x'-lift v x) (lift v y'-lift v y)
        (lift v z'-lift v z-(lift v x'-lift v x)*lift v y) :=
    unip_sub _ _ _ _ _ _
  refine ⟨hh 0 1 x x' (fun v => ?_),hh 1 2 y y' (fun v => ?_),?_⟩
  · rw [hu,lift_sub]
    exact (entry_unip _ _ _).1
  · rw [hu,lift_sub]
    exact (entry_unip _ _ _).2.1
  · intro hx _
    apply hh 0 2 z z'
    intro v
    rw [hu,lift_sub,hx,sub_self,zero_mul,sub_zero]
    exact (entry_unip _ _ _).2.2

theorem siegelBand_volume (P C : Subgroup (CubicArchGroup K)) (Ω D : Set (CubicArchGroup K))
    (hΩ : Ω ⊆ (P : Set (CubicArchGroup K))) (hc : IsCompact Ω)
    (hC : IsCompact (C : Set (CubicArchGroup K))) (hD : IsCompact D)
    (ha : ∀ i j, torus i j ∈ P)
    (hcomm : ∀ i j k, k ∈ P → k ∈ C → Commute (torus i j) k)
    (hd : ∀ i j g, g ∈ Ω → (torus i j)⁻¹ * g * torus i j ∈ D)
    (hu : ∀ x y z, unipotent x y z ∈ P) :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ i j,
      cubicArchHaarMeasure K (siegelBand Ω (torus i j) C) ≤
        V * (2:ℝ≥0∞)⁻¹^cubicBandExponent (Module.finrank ℚ K) i j := by
  obtain ⟨R,hR,hsep⟩ := unipotent_separation _ ((hc.mul hC).mul hc.inv)
  exact cubicSiegelBands_volume (cubicArchHaarMeasure K) P C Ω D hΩ hc hC hD torus ha hcomm hd _
    unipotent unipotent_continuous hu R hR hsep unipotent_contract

end CubicSiegel
end SelmerRank

