import SelmerRank.HigherWindowDomain

/-! The measure of the deleted bands alone, without a lattice-point
condition or a vanishing pattern. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3800
set_option Elab.async false
noncomputable section
open NumberField Set MeasureTheory
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open QuarticPoint (WeilPGL2Input)
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K] {r s : ℕ}
variable {G : InfinitePlace K → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [MeasurableSpace (Arch G)] {T : (Fin r → ℕ) → Arch G}

theorem deep_measure (μ : Measure (Arch G)) (B : BandData (Arch G) T) (D : CuspData)
    (hs : 0 < s) (hD : D.TorusCompatible r s)
    (hv : ∃ V : ℝ, 0 ≤ V ∧ ∀ b, μ (band B b) ≤
      ENNReal.ofReal (V * Real.exp (-rootLog D s (radii (spacing K s) b)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ε : ℝ, μ (deep B s t ε) ≤ ENNReal.ofReal (C * Real.exp (-ε*t)) := by
  obtain ⟨V,hV,hv⟩ := hv
  let z := spacing K s
  have hz : 0 < z := spacing_pos s hs
  have he (b : Fin r → ℕ) : μ (band B b) ≤ ENNReal.ofReal (V * decay z b) := by
    refine (hv b).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hV))
    have h := CuspData.logRootSum_lower hD hs _ (cuspLogCoordinates_nonneg (radii z b)
      (fun i => Real.one_le_exp (mul_nonneg hz.le (Nat.cast_nonneg _))))
    rw [log_sum] at h
    rw [decay,neg_mul,Real.exp_le_exp]
    exact neg_le_neg h
  have hq : 0 ≤ (1 - Real.exp (-z))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)))
  refine ⟨V*r*(1-Real.exp (-z))⁻¹ ^ r, by positivity, fun t ε => ?_⟩
  refine (measure_iUnion_le _).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  refine (Finset.sum_le_sum fun b _ => he b.val).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg hV (decay_pos _ _).le),←Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.sum_image (f:=decay z) (g:=Subtype.val) Subtype.val_injective.injOn]
  have hS : ∀ b ∈ S.image Subtype.val, ∃ i, ε*t < z*b i := by
    intro b hb
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
    exact q.property
  refine (mul_le_mul_of_nonneg_left (tail z hz (ε*t) _ hS) hV).trans_eq ?_
  rw [neg_mul]
  ring

theorem deep_measure_four (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 0 < Z →
      QuadricWeilBeta.gauge K (deep B 4 (Real.log Z/24) ε) ≤ ENNReal.ofReal (C * Z^(-ε/24)) := by
  obtain ⟨C,hC,h⟩ := deep_measure (QuadricWeilBeta.gauge K) B cuspData4 (by decide)
    cuspTorus4 (four_bands hW B hu)
  refine ⟨C,hC,fun Z ε hZ => ?_⟩
  rw [Real.rpow_def_of_pos hZ,show Real.log Z*(-ε/24) = -ε*(Real.log Z/24) by ring]
  exact h _ _

theorem deep_measure_five (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 0 < Z →
      PfaffianWeilBeta.gauge K (deep B 5 (Real.log Z/60) ε) ≤ ENNReal.ofReal (C * Z^(-ε/60)) := by
  obtain ⟨C,hC,h⟩ := deep_measure (PfaffianWeilBeta.gauge K) B cuspData5 (by decide)
    cuspTorus5 (five_bands hW B hu)
  refine ⟨C,hC,fun Z ε hZ => ?_⟩
  rw [Real.rpow_def_of_pos hZ,show Real.log Z*(-ε/60) = -ε*(Real.log Z/60) by ring]
  exact h _ _


variable {I : Type} [Fintype I]

section Translate
variable [∀ v, IsTopologicalGroup (G v)] [BorelSpace (Arch G)]

theorem translated_measure (μ : Measure (Arch G)) [μ.IsHaarMeasure]
    (B : BandData (Arch G) T) (δ : I → Arch G) (s : ℕ) (e : ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z ε : ℝ, 0 < Z →
      μ (deep B s (Real.log Z/e) ε) ≤ ENNReal.ofReal (C * Z^(-ε/e))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ⊆ cover B δ, ∀ Z ε : ℝ, 0 < Z →
      μ (F \ core B δ (spacing K s) (ε*(Real.log Z/e))) ≤ ENNReal.ofReal (C * Z^(-ε/e)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨∑ _i : I, C, Finset.sum_nonneg (fun _ _ => hC),fun F hF Z ε hZ => ?_⟩
  have he := complement_integral B δ μ (spacing K s) (ε*(Real.log Z/e)) F hF (fun _ => 1)
  simp only [setLIntegral_const,one_mul] at he
  refine he.trans ?_
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hC (Real.rpow_nonneg hZ.le _))]
  exact Finset.sum_le_sum fun _ _ => h Z ε hZ

end Translate

theorem complement_measure_four (hW : WeilPGL2Input K)
    (B : BandData (QuadricWeilBeta.Arch K) fourTorus)
    (hu : ∀ x, unipotent (fourDual K) rootsFour x ∈ B.P)
    (δ : I → QuadricWeilBeta.Arch K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ⊆ cover B δ, ∀ Z ε : ℝ, 0 < Z →
      QuadricWeilBeta.gauge K (F \ core B δ (spacing K 4) (ε*(Real.log Z/24))) ≤
        ENNReal.ofReal (C * Z^(-ε/24)) := by
  let := QuadricWeilBeta.gauge_haar hW
  exact translated_measure (QuadricWeilBeta.gauge K) B δ 4 24 (deep_measure_four hW B hu)

theorem complement_measure_five (hW : WeilPGL2Input K)
    (B : BandData (PfaffianWeilBeta.Arch K) fiveTorus)
    (hu : ∀ x, unipotent (fiveDual K) rootsFive x ∈ B.P)
    (δ : I → PfaffianWeilBeta.Arch K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F ⊆ cover B δ, ∀ Z ε : ℝ, 0 < Z →
      PfaffianWeilBeta.gauge K (F \ core B δ (spacing K 5) (ε*(Real.log Z/60))) ≤
        ENNReal.ofReal (C * Z^(-ε/60)) := by
  let := PfaffianWeilBeta.gauge_haar hW
  exact translated_measure (PfaffianWeilBeta.gauge K) B δ 5 60 (deep_measure_five hW B hu)

theorem restore_volume {X : Type} [MeasurableSpace X] (μ : Measure X) (F S : Set X)
    (hF : μ F ≠ ⊤) (hS : MeasurableSet S) (C M w Z ε e d : ℝ)
    (hC : 0 ≤ C) (hZ : 0 < Z)
    (hvol : μ (F \ S) ≤ ENNReal.ofReal (C * Z^(-ε/e)))
    (hw : |w| ≤ M * Z^(d/e)) :
    |(μ F).toReal*w - (μ (F ∩ S)).toReal*w| ≤ M*C*Z^((d-ε)/e) := by
  have h₁ := ne_top_of_le_ne_top hF (measure_mono (Set.inter_subset_left (s:=F) (t:=S)))
  have h₂ := ne_top_of_le_ne_top hF (measure_mono (Set.sdiff_subset (s:=F) (t:=S)))
  have he : (μ F).toReal = (μ (F ∩ S)).toReal + (μ (F \ S)).toReal := by
    rw [←ENNReal.toReal_add h₁ h₂,measure_inter_add_sdiff F hS]
  have hq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg hZ.le _))] at hq
  rw [he,add_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  refine (mul_le_mul hq hw (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg hZ.le _))).trans_eq ?_
  rw [show (d-ε)/e = -ε/e + d/e by ring,Real.rpow_add hZ]
  ring

end SelmerRank.HigherSiegel
