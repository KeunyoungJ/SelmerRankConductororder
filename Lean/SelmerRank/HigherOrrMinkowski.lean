import SelmerRank.HigherOrrRowHeight
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! The first Minkowski theorem gives a uniform lower bound for
covolume when the lattice avoids a fixed ball away from zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix Module MeasureTheory
open scoped Classical NumberField MatrixGroups ENNReal
namespace SelmerRank.HigherRecord
open HigherWeilLattice HigherSiegel
attribute [local instance] QuarticPGLChart.completionNormed
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem orr_minkowski {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ x ∈ L, ‖x‖ ≤ r → x = 0) → c ≤ ZLattice.covolume L volume := by
  let s := Metric.closedBall (0:E) r
  let d := finrank ℝ E
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hs : 0 < (volume : Measure E).real s :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hr).ne' measure_closedBall_lt_top.ne
  refine ⟨volume.real s / 2^d,by positivity,fun L _ _ hL => ?_⟩
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  let hF := ZLattice.isAddFundamentalDomain b volume
  let : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have h : volume s ≤ volume F * 2^d := by
    by_contra! he
    have hsymm : ∀ x ∈ s, -x ∈ s := by
      intro x hx
      simpa [s,Metric.mem_closedBall,dist_zero_right] using hx
    obtain ⟨x,hx,hm⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L:=L.toAddSubgroup) hF hsymm (convex_closedBall 0 r) he
    exact hx (Subtype.ext (hL x.val x.property (by simpa [s,Metric.mem_closedBall,dist_zero_right] using hm)))
  have hF' : volume F < ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  rw [div_le_iff₀ (by positivity),ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hF'.ne (by finiteness)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] at ht
  exact ht


theorem orr_moved_lower (r : ℝ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : RegularMatrix m K,
      (∀ a : Fin m → 𝓞 K, ‖coords m K (matrixEquiv A (orrMixedRow a))‖ ≤ r → a = 0) →
      c ≤ modulus A.val := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : SecondCountableTopology (mixedSpace K) := inferInstance
  let : BorelSpace (Space m K) := Pi.borelSpace
  let : MeasurableAdd (mixedSpace K) := inferInstance
  let : Measure.IsAddHaarMeasure (volume : Measure (Space m K)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (mixedSpace K)))
  let I : Ideals m K := fun _ => 1
  have hI := ZLattice.covolume_pos (lattice I)
  obtain ⟨b,hb,h⟩ := orr_minkowski (E:=Index m K → ℝ) r hr
  refine ⟨b / ZLattice.covolume (lattice I),by positivity,fun A hA => ?_⟩
  apply (div_le_iff₀ hI).mpr
  rw [←moved_covolume]
  apply h (moved I A)
  intro x hx hn
  let e := (matrixEquiv A).trans (coords m K)
  change e.symm x ∈ lattice I at hx
  rw [lattice_mem] at hx
  obtain ⟨z,hz,he⟩ := hx
  have ht (i : Fin m) : ∃ a : 𝓞 K, (a:K) = z i := by
    have h₁ := hz i
    rw [show (I i).val = 1 from rfl,FractionalIdeal.mem_one_iff] at h₁
    exact h₁
  choose a ha using ht
  have he' : e (orrMixedRow a) = x := by
    apply e.symm.injective
    rw [e.symm_apply_apply,←he]
    exact funext fun i => congrArg (mixedEmbedding K) (ha i)
  have h₀ := hA a (he'.symm ▸ hn)
  rw [←he',h₀,show orrMixedRow (0 : Fin m → 𝓞 K) = 0 by funext i; simp [orrMixedRow],map_zero]


theorem orr_arch_small [NeZero m] (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : RegularMatrix m K),
      (∀ a : Fin m → 𝓞 K, (∀ v j, ‖act A.val (tupleEquiv m K (orrMixedRow a)) v j‖ ≤
        1 / (2*(m:ℝ))) → a = 0) → c ≤ modulus A.val := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  let g := (coords m K).symm.toContinuousLinearMap
  let r := 1 / (2*(m:ℝ)*(‖g‖+1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨c,hc,h⟩ := orr_moved_lower (m:=m) (K:=K) r hr
  refine ⟨c,hc,fun A hA => h A (fun a ha => hA a (fun v j => ?_))⟩
  let y := matrixEquiv A (orrMixedRow a)
  have he : ‖y‖ ≤ ‖g‖*r := by
    have h₁ := (g.le_opNorm (coords m K y)).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg g))
    rwa [show g (coords m K y) = y from (coords m K).symm_apply_apply _] at h₁
  have h₂ : ‖y‖ ≤ 1 / (2*(m:ℝ)) := by
    apply he.trans
    unfold r
    field_simp
    linarith
  have h₃ := (norm_le_pi_norm y j).trans h₂
  rw [norm_eq_sup'_normAtPlace] at h₃
  have h₄ := (Finset.le_sup' _ (Finset.mem_univ v)).trans h₃
  rw [←operator_apply]
  exact (QuarticPoint.archCompletionOfMixed_norm _ _).trans_le h₄

end SelmerRank.HigherRecord
