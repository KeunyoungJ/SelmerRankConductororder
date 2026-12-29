import SelmerRank.PairContent
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

set_option autoImplicit false
noncomputable section
open NumberField InfinitePlace Module NumberField.Units.dirichletUnitTheorem
open scoped NumberField Classical BigOperators nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def archLocalHeight (p : Pair K) (v : InfinitePlace K) : ℝ :=
  max (v p.val.1 ^ 3) (v p.val.2 ^ 2)

omit [NumberField K] in
theorem archLocalHeight_pos (p : Pair K) (v : InfinitePlace K) :
    0 < archLocalHeight p v := by
  by_cases ha : p.val.1 = 0
  · have hb : p.val.2 ≠ 0 := fun h => p.property (by simp [ha,h])
    exact (pow_pos (InfinitePlace.pos_iff.mpr hb) 2).trans_le (le_max_right _ _)
  · exact (pow_pos (InfinitePlace.pos_iff.mpr ha) 3).trans_le (le_max_left _ _)

omit [NumberField K] in
theorem archLocalHeight_twistSq (p : Pair K) (u : Kˣ) (v : InfinitePlace K) :
    archLocalHeight (twistPair (u^2) p) v = (v (u:K))^12 * archLocalHeight p v := by
  simp only [archLocalHeight,twistPair,Units.val_pow_eq_pow_val,map_mul,map_pow,mul_pow]
  norm_num [← pow_mul]
  rw [mul_max_of_nonneg _ _ (by positivity)]

theorem log_archHeight (p : Pair K) :
    Real.log (archHeight p) = ∑ v : InfinitePlace K,
      (v.mult:ℝ)*Real.log (archLocalHeight p v) := by
  unfold archHeight
  change Real.log (∏ v : InfinitePlace K, archLocalHeight p v ^ v.mult) = _
  rw [Real.log_prod (fun v _ => pow_ne_zero _ (archLocalHeight_pos p v).ne')]
  simp_rw [Real.log_pow]

def meanLogHeight (p : Pair K) : ℝ := Real.log (archHeight p) / finrank ℚ K

def unitLogCoordinate (p : Pair K) : logSpace K :=
  fun v => (v.val.mult:ℝ)*(Real.log (archLocalHeight p v.val)-meanLogHeight p)/12

def unitScale (u : (𝓞 K)ˣ) (p : Pair K) : Pair K :=
  twistPair ((Units.map (algebraMap (𝓞 K) K).toMonoidHom u)^2) p

omit [NumberField K] in
theorem log_archLocalHeight_unitScale (u : (𝓞 K)ˣ) (p : Pair K) (v : InfinitePlace K) :
    Real.log (archLocalHeight (unitScale u p) v) =
      12 * Real.log (v (u:K)) + Real.log (archLocalHeight p v) := by
  unfold unitScale
  rw [archLocalHeight_twistSq]
  change Real.log (v (u:K)^12 * archLocalHeight p v) = _
  rw [Real.log_mul (pow_ne_zero _ (NumberField.Units.pos_at_place u v).ne')
    (archLocalHeight_pos p v).ne',Real.log_pow]
  norm_num

theorem meanLogHeight_unitScale (u : (𝓞 K)ˣ) (p : Pair K) :
    meanLogHeight (unitScale u p) = meanLogHeight p := by
  unfold meanLogHeight
  congr 1
  simp_rw [log_archHeight, log_archLocalHeight_unitScale, mul_add, Finset.sum_add_distrib]
  have h : ∑ v : InfinitePlace K, (v.mult:ℝ) * ((12:ℝ)*Real.log (v (u:K))) = 0 := by
    simp_rw [mul_left_comm _ (12:ℝ),← Finset.mul_sum,Units.sum_mult_mul_log,mul_zero]
  rw [h,zero_add]

theorem unitLogCoordinate_scale (p : Pair K) (u : (𝓞 K)ˣ) :
    unitLogCoordinate (unitScale u p) =
      unitLogCoordinate p + Units.logEmbedding K (Additive.ofMul u) := by
  funext v
  simp only [unitLogCoordinate,Pi.add_apply,logEmbedding_component,meanLogHeight_unitScale,
    log_archLocalHeight_unitScale]
  ring

def unitRegionBasis (K : Type) [Field K] [NumberField K] :
    Basis (Fin (Units.rank K)) ℝ (logSpace K) :=
  (Units.basisUnitLattice K).ofZLatticeBasis ℝ (Units.unitLattice K)

def inUnitRegion (p : Pair K) : Prop :=
  unitLogCoordinate p ∈ ZSpan.fundamentalDomain (unitRegionBasis K)

theorem unitRegionBasis_span :
    Submodule.span ℤ (Set.range (unitRegionBasis K)) = Units.unitLattice K :=
  (Units.basisUnitLattice K).ofZLatticeBasis_span ℝ (Units.unitLattice K)

theorem unitScale_exists_region (p : Pair K) : ∃ u : (𝓞 K)ˣ, inUnitRegion (unitScale u p) := by
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (unitRegionBasis K) (unitLogCoordinate p)
  have hv' : (v : logSpace K) ∈ Units.unitLattice K := by
    rw [← unitRegionBasis_span]
    exact v.property
  obtain ⟨u,hu⟩ := hv'
  refine ⟨u.toMul,?_⟩
  unfold inUnitRegion
  rw [unitLogCoordinate_scale]
  change unitLogCoordinate p + Units.logEmbedding K u ∈ _
  rw [show Units.logEmbedding K u = (v:logSpace K) from hu.2,add_comm]
  exact hv

theorem unitScale_region_unique (p : Pair K) (hp : inUnitRegion p)
    (u : (𝓞 K)ˣ) (hu : inUnitRegion (unitScale u p)) : u ∈ Units.torsion K := by
  rw [← logEmbedding_eq_zero_iff]
  let v : Submodule.span ℤ (Set.range (unitRegionBasis K)) :=
    ⟨Units.logEmbedding K (Additive.ofMul u), by
      rw [unitRegionBasis_span]
      exact ⟨Additive.ofMul u,Submodule.mem_top,rfl⟩⟩
  have hv : v +ᵥ unitLogCoordinate p ∈ ZSpan.fundamentalDomain (unitRegionBasis K) := by
    change (v:logSpace K) + unitLogCoordinate p ∈ _
    rw [add_comm,← unitLogCoordinate_scale]
    exact hu
  have hz : (0 : Submodule.span ℤ (Set.range (unitRegionBasis K))) +ᵥ unitLogCoordinate p ∈
      ZSpan.fundamentalDomain (unitRegionBasis K) := by
    change (0:logSpace K)+unitLogCoordinate p ∈ _
    rw [zero_add]
    exact hp
  obtain ⟨a,ha,huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (unitRegionBasis K) (unitLogCoordinate p)
  have he := (huniq v hv).trans (huniq 0 hz).symm
  exact congrArg Subtype.val he

theorem unitScale_content (u : (𝓞 K)ˣ) (p : Pair K) :
    contentIdeal (unitScale u p) = contentIdeal p := by
  rw [unitScale,contentIdeal_twistSq]
  have he : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((u:K)) = 1 := by
    rw [← show FractionalIdeal.spanSingleton (𝓞 K)⁰ (1:K) = 1 from map_one _]
    exact FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
      ⟨u⁻¹,by simp [Units.smul_def,Algebra.smul_def]⟩
  change FractionalIdeal.spanSingleton (𝓞 K)⁰ (u:K)*contentIdeal p = _
  rw [he,one_mul]

omit [NumberField K] in
theorem unitScale_class (u : (𝓞 K)ˣ) (p : Pair K) :
    Quotient.mk (scale K 2) (unitScale u p) = Quotient.mk (scale K 2) p := by
  apply Quotient.sound
  apply (scale K 2).iseqv.symm
  exact ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u,
    by simp [unitScale,twistPair,← pow_mul],
    by simp [unitScale,twistPair,← pow_mul]⟩

theorem classContent_region (E : IsoClass K) :
    ∃ p : Pair K, Quotient.mk (scale K 2) p = E ∧
      contentIdeal p = ((chosenContent (classContent E)).val : NFFractionalIdeal K) ∧
      inUnitRegion p := by
  obtain ⟨p,hp,hc⟩ := classContent_representative E
  obtain ⟨u,hu⟩ := unitScale_exists_region p
  exact ⟨unitScale u p,(unitScale_class u p).trans hp,(unitScale_content u p).trans hc,hu⟩

theorem unitRegion_same_content (p q : Pair K) (he : (scale K 2).r p q)
    (hc : contentIdeal p = contentIdeal q) (hp : inUnitRegion p) (hq : inUnitRegion q) :
    ∃ u : Units.torsion K, q = unitScale u.val p := by
  obtain ⟨u,hu⟩ := unit_of_same_content p q he hc
  change q = unitScale u p at hu
  exact ⟨⟨u,unitScale_region_unique p hp u (hu ▸ hq)⟩,hu⟩

def centeredLog (p : Pair K) (v : InfinitePlace K) : ℝ :=
  (v.mult:ℝ)*(Real.log (archLocalHeight p v)-meanLogHeight p)/12

theorem centeredLog_sum (p : Pair K) : ∑ v : InfinitePlace K, centeredLog p v = 0 := by
  have hd : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  simp only [centeredLog,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Nat.cast_sum,sum_mult_eq,← log_archHeight,meanLogHeight]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem unitRegion_height_bound : ∃ C : ℝ, 0 < C ∧
    ∀ p : Pair K, inUnitRegion p → ∀ v : InfinitePlace K,
      archLocalHeight p v ≤ C * (archHeight p)^(1/(Module.finrank ℚ K:ℝ)) := by
  let B : ℝ := ∑ i, ‖unitRegionBasis K i‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  let R := (Fintype.card (InfinitePlace K):ℝ)*B
  have hR : 0 ≤ R := by positivity
  refine ⟨Real.exp (12*R),Real.exp_pos _,?_⟩
  intro p hp v
  have hfr := (ZSpan.fract_eq_self (b := unitRegionBasis K)).mpr hp
  have hn : ‖unitLogCoordinate p‖ ≤ B := by
    rw [← hfr]
    exact ZSpan.norm_fract_le _ _
  have hother (w : InfinitePlace K) (hw : w ≠ w₀) :
      |centeredLog p w| ≤ B := by
    calc
      _ = ‖unitLogCoordinate p ⟨w,hw⟩‖ := Real.norm_eq_abs _ |>.symm
      _ ≤ _ := (norm_le_pi_norm (unitLogCoordinate p) ⟨w,hw⟩).trans hn
  have hcenter : centeredLog p v ≤ R := by
    by_cases hv : v = w₀
    · subst v
      have hh := Finset.sum_erase_add (Finset.univ : Finset (InfinitePlace K))
        (centeredLog p) (Finset.mem_univ w₀)
      rw [centeredLog_sum] at hh
      have he : centeredLog p w₀ = ∑ w ∈ Finset.univ.erase w₀, -centeredLog p w := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [he]
      calc
        _ ≤ ∑ w ∈ Finset.univ.erase w₀, B := Finset.sum_le_sum fun w hw =>
          (neg_le_abs _).trans (hother w (Finset.ne_of_mem_erase hw))
        _ ≤ R := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hB
    · exact ((le_abs_self _).trans (hother v hv)).trans
        (le_mul_of_one_le_left hB (by exact_mod_cast Fintype.card_pos))
  have hv' : 1 ≤ (v.mult:ℝ) := one_le_mult
  have hlog : Real.log (archLocalHeight p v) ≤ 12*R + meanLogHeight p := by
    unfold centeredLog at hcenter
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right hv' (show 0 ≤ Real.log (archLocalHeight p v)-meanLogHeight p by linarith)
    nlinarith
  apply (Real.log_le_log_iff (archLocalHeight_pos p v) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (archHeight_pos p) _))).mp
  rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos (archHeight_pos p) _).ne',
    Real.log_exp,Real.log_rpow (archHeight_pos p)]
  unfold meanLogHeight at hlog
  simpa only [one_div_mul_eq_div] using hlog

end SelmerRank
