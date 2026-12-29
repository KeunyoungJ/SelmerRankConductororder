import SelmerRank.ArchShapeLaw
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace NumberField.mixedEmbedding MeasureTheory Set
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem archCenter_continuousAt (p : ArchPair K) (hp : archRegular p) :
    ContinuousAt archCenter p := by
  apply continuousAt_pi.mpr
  intro v
  unfold archCenter
  exact (continuousAt_const.mul (((placeHeight_continuous v.val).continuousAt.log
    (placeHeight_pos p hp _).ne').sub
      (archPairHeight_continuous.continuousAt.log (archPairHeight_pos p hp).ne' |>.div_const _))).div_const _

theorem archRegular_isOpen : IsOpen {p : ArchPair K | archRegular p} := by
  unfold archRegular
  rw [show {p : ArchPair K | ∀ v : InfinitePlace K, 0 < normAtPlace v p.1 ∧
      0 < normAtPlace v p.2 ∧ 0 < normAtPlace v (archDiscriminant p)} =
      ⋂ v : InfinitePlace K, {p : ArchPair K | 0 < normAtPlace v p.1 ∧
      0 < normAtPlace v p.2 ∧ 0 < normAtPlace v (archDiscriminant p)} by ext p; simp]
  apply isOpen_iInter_of_finite
  intro v
  exact (isOpen_lt continuous_const ((continuous_normAtPlace v).comp continuous_fst)).inter
    ((isOpen_lt continuous_const ((continuous_normAtPlace v).comp continuous_snd)).inter
      (isOpen_lt continuous_const ((continuous_normAtPlace v).comp archDiscriminant_continuous)))

theorem archCenter_exists (x : logSpace K) :
    ∃ p : ArchPair K, archRegular p ∧ archPairHeight p < 1 ∧ archCenter p = x := by
  let y (v : InfinitePlace K) : ℝ := if hv : v ≠ w₀ then x ⟨v,hv⟩ else 0
  let g (v : InfinitePlace K) : ℝ := if v = w₀ then -(∑ w ∈ Finset.univ.erase w₀, y w) else y v
  have hg : ∑ v : InfinitePlace K, g v = 0 := by
    rw [← Finset.sum_erase_add Finset.univ g (Finset.mem_univ w₀)]
    have he : ∑ w ∈ Finset.univ.erase w₀, g w = ∑ w ∈ Finset.univ.erase w₀, y w := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [g,Finset.ne_of_mem_erase hw]
    rw [he]
    simp [g]
  let L (v : InfinitePlace K) : ℝ := 12*g v/(v.mult:ℝ)-1
  have hm (v : InfinitePlace K) : 0 < (v.mult:ℝ) := zero_lt_one.trans_le one_le_mult
  have hL : ∑ v : InfinitePlace K, (v.mult:ℝ)*L v = -(Module.finrank ℚ K:ℝ) := by
    simp only [L,mul_sub,mul_one]
    have hc (v : InfinitePlace K) : (v.mult:ℝ)*(12*g v/(v.mult:ℝ)) = 12*g v := by
      field_simp [(hm v).ne']
    simp_rw [hc]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hg,mul_zero,← Nat.cast_sum,sum_mult_eq,zero_sub]
  let A : realSpace K := fun v => Real.exp (L v/3)
  let B : realSpace K := fun v => Real.exp (L v/2)
  let p : ArchPair K := (mixedSpaceOfRealSpace A,mixedSpaceOfRealSpace B)
  have hA (v : InfinitePlace K) : normAtPlace v p.1 = A v :=
    normAtPlace_mixedSpaceOfRealSpace (Real.exp_nonneg _)
  have hB (v : InfinitePlace K) : normAtPlace v p.2 = B v :=
    normAtPlace_mixedSpaceOfRealSpace (Real.exp_nonneg _)
  have hp : archRegular p := by
    intro v
    rw [hA,hB,archDisc_norm]
    refine ⟨Real.exp_pos _,Real.exp_pos _,?_⟩
    have h : 0 < 4*A v^3+27*B v^2 := by dsimp [A,B]; positivity
    have hv : normAtPlace v (archForm p) = 4*A v^3+27*B v^2 := by
      rcases isReal_or_isComplex v with hr|hc
      · rw [normAtPlace_apply_of_isReal hr]
        change ‖4*A v^3+27*B v^2‖ = _
        rw [Real.norm_eq_abs,abs_of_pos h]
      · rw [normAtPlace_apply_of_isComplex hc]
        change ‖(4:ℂ)*(A v:ℂ)^3+27*(B v:ℂ)^2‖ = _
        rw [← show ((4*A v^3+27*B v^2:ℝ):ℂ) = 4*(A v:ℂ)^3+27*(B v:ℂ)^2 by push_cast; rfl,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    rw [hv]
    positivity
  have hh (v : InfinitePlace K) : placeHeight p v = Real.exp (L v) := by
    unfold placeHeight
    rw [hA,hB]
    simp only [A,B,← Real.exp_nat_mul]
    push_cast
    rw [show (3:ℝ)*(L v/3) = L v by ring,show (2:ℝ)*(L v/2) = L v by ring,max_self]
  have hlog : Real.log (archPairHeight p) = -(Module.finrank ℚ K:ℝ) := by
    rw [archPairHeight_log p hp]
    simp_rw [hh,Real.log_exp]
    exact hL
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  refine ⟨p,hp,?_,?_⟩
  · apply (Real.log_lt_log_iff (archPairHeight_pos p hp) zero_lt_one).mp
    rw [hlog,Real.log_one]
    linarith
  · funext v
    unfold archCenter
    rw [hh,Real.log_exp,hlog]
    have hg' : g v.val = x v := by simp [g,y,v.property]
    rw [show -(Module.finrank ℚ K:ℝ)/(Module.finrank ℚ K:ℝ) = -1 by field_simp]
    dsimp only [L]
    rw [hg']
    field_simp [(hm v.val).ne']
    ring

theorem shapeMeasure_positive : 0 < shapeMeasure K univ := by
  let b := unitRegionBasis K
  let x : logSpace K := b.repr.symm (∑ i : Fin (Units.rank K), Finsupp.single i (1/2:ℝ))
  have hx (i : Fin (Units.rank K)) : b.repr x i = 1/2 := by
    simp [x,Finsupp.finsetSum_apply,Finsupp.single_apply]
  obtain ⟨p,hp,hH,hcenter⟩ := archCenter_exists x
  have hrepr (i : Fin (Units.rank K)) :
      ContinuousAt (fun q : ArchPair K => b.repr (archCenter q) i) p := by
    exact ((b.coord i).continuous_of_finiteDimensional.continuousAt).comp (archCenter_continuousAt p hp)
  have hreg : ∀ᶠ q in 𝓝 p, archRegular q := archRegular_isOpen.mem_nhds hp
  have hheight : ∀ᶠ q in 𝓝 p, archPairHeight q < 1 :=
    archPairHeight_continuous.continuousAt.eventually_lt continuousAt_const hH
  have hc : ∀ᶠ q in 𝓝 p, ∀ i : Fin (Units.rank K), 0 < b.repr (archCenter q) i ∧ b.repr (archCenter q) i < 1 := by
    rw [Filter.eventually_all]
    intro i
    have hh : b.repr (archCenter p) i = 1/2 := by rw [hcenter,hx]
    exact (continuousAt_const.eventually_lt (hrepr i) (by rw [hh]; norm_num)).and
      ((hrepr i).eventually_lt continuousAt_const (by rw [hh]; norm_num))
  rw [shapeMeasure_apply MeasurableSet.univ]
  let hhaar : Measure.IsAddHaarMeasure (volume : Measure (mixedSpace K)) := inferInstance
  let hpos : Measure.IsOpenPosMeasure (volume : Measure (mixedSpace K)) := hhaar.toIsOpenPosMeasure
  change 0 < ((volume : Measure (mixedSpace K)).prod volume) (archShell 1 univ)
  apply Measure.measure_pos_of_mem_nhds _ (x := p)
  filter_upwards [hreg,hheight,hc] with q hq hqH hqc
  refine ⟨⟨hq,?_⟩,hqH,mem_univ _⟩
  exact (ZSpan.mem_fundamentalDomain (b := unitRegionBasis K)).mpr fun i => ⟨(hqc i).1.le,(hqc i).2⟩

end SelmerRank
