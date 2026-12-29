import SelmerRank.HigherArchTorusMeasure

/-! Continuous inverse to the additive reindexing of matrix entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart CubicWeilArch CubicWeilUnfold HigherWeilDerivative
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {K : Type} [Field K] [NumberField K] {d m n : ℕ}

def rowPack (e : Axis d ≃ Block m n) (z : Arch m K × Arch n K) : Axis d → mixedSpace K :=
  packBlock e (Matrix.of fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => z.1 v i j))
    (Matrix.of fun i j => InfiniteAdeleRing.ringEquiv_mixedSpace K (fun v => z.2 v i j))

theorem rowPack_right (e : Axis d ≃ Block m n) (z : Arch m K × Arch n K) :
    blockRows e (rowPack e z) = z := by
  rw [rowPack,blockRows_pack]
  apply Prod.ext <;> funext v i j <;> dsimp only [Matrix.of_apply] <;>
    rw [←CubicWeilLattice.tupleEquiv_mul, RingEquiv.symm_apply_apply]

theorem rowPack_left (e : Axis d ≃ Block m n) (x : Axis d → mixedSpace K) :
    rowPack e (blockRows e x) = x := by
  funext i
  apply mixedTuple_injective
  funext v
  rw [←CubicWeilLattice.tupleEquiv_mul]
  simp only [rowPack,packBlock,blockRows,mixedRows,Matrix.of_apply]
  cases h : e i <;> simp only [Sum.elim_inl,Sum.elim_inr,RingEquiv.symm_apply_apply] <;>
    rw [←h,e.symm_apply_apply,←CubicWeilLattice.tupleEquiv_mul]

omit [NumberField K] in
theorem rowPack_continuous (e : Axis d ≃ Block m n) :
    Continuous (rowPack (K:=K) e) := by
  apply continuous_pi
  intro i
  simp only [rowPack,packBlock]
  cases e i with
  | inl p =>
    simp only [Sum.elim_inl,Matrix.of_apply,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Continuous.prodMk
    · exact continuous_pi fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.comp
        ((continuous_apply p.2).comp ((continuous_apply p.1).comp ((continuous_apply v.val).comp continuous_fst)))
    · exact continuous_pi fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.comp
        ((continuous_apply p.2).comp ((continuous_apply p.1).comp ((continuous_apply v.val).comp continuous_fst)))
  | inr p =>
    simp only [Sum.elim_inr,Matrix.of_apply,InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    apply Continuous.prodMk
    · exact continuous_pi fun v => (Completion.isometryEquivRealOfIsReal v.property).isometry_toFun.continuous.comp
        ((continuous_apply p.2).comp ((continuous_apply p.1).comp ((continuous_apply v.val).comp continuous_snd)))
    · exact continuous_pi fun v => (Completion.isometryEquivComplexOfIsComplex v.property).isometry_toFun.continuous.comp
        ((continuous_apply p.2).comp ((continuous_apply p.1).comp ((continuous_apply v.val).comp continuous_snd)))


theorem blockRows_image (e : Axis d ≃ Block m n) (S : Set (Axis d → mixedSpace K)) :
    blockRows e '' S = rowPack e ⁻¹' S := by
  ext x
  exact ⟨by rintro ⟨y,hy,rfl⟩; simpa [rowPack_left] using hy,
    fun hx => ⟨rowPack e x,hx,rowPack_right e x⟩⟩

theorem blockRows_volume (e : Axis d ≃ Block m n) (S : Set (Axis d → mixedSpace K))
    (hS : MeasurableSet S) : ((rowVolume K m).prod (rowVolume K n)) (blockRows e '' S) = volume S := by
  have hm : MeasurableSet (blockRows e '' S) := by
    rw [blockRows_image]
    exact hS.preimage (rowPack_continuous e).measurable
  rw [←(blockRows_preserving e).map_eq,Measure.map_apply (blockRows_preserving e).measurable hm,
    Set.preimage_image_eq _ (Function.LeftInverse.injective (rowPack_left e))]

theorem pair_density_lower (m n : ℕ) (η : ℝ≥0∞) (hη : 1 < η) :
    ∃ U ∈ 𝓝 (⟨fun _ => (1 : Matrix (Fin m) (Fin m) _),fun _ => (1 : Matrix (Fin n) (Fin n) _)⟩ :
      Arch m K × Arch n K), ∀ x ∈ U, η⁻¹ ≤ matrixDensity m x.1 * matrixDensity n x.2 := by
  let z : Arch m K × Arch n K := ⟨fun _ => (1 : Matrix (Fin m) (Fin m) _),fun _ => (1 : Matrix (Fin n) (Fin n) _)⟩
  have h₁ := (matrix_density_tendsto (K:=K) m).comp (continuous_fst.tendsto z)
  have h₂ := (matrix_density_tendsto (K:=K) n).comp (continuous_snd.tendsto z)
  have h := ENNReal.Tendsto.mul h₁ (Or.inl one_ne_zero) h₂ (Or.inl one_ne_zero)
  rw [one_mul] at h
  exact ⟨_, h.eventually (eventually_ge_nhds (by simpa using (ENNReal.inv_lt_inv.mpr hη))),fun _ hx => hx⟩

end SelmerRank.HigherSiegel
