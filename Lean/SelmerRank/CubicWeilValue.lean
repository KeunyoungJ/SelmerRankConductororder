import SelmerRank.CubicWeilDomain
import SelmerRank.QuarticWeilInput
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
The approved input `QuarticPoint.WeilPGL2Input` only treats PGL₂.
Weil, *Adeles and Algebraic Groups* (IAS, 1961), Theorem 3.3.1, p. 48,
gives mn/ν in the notation of §§3.3–3.4. Both split cases have D = K
and n = ν = 1, but the cubic calculation needs m = 3 in place of m = 2.
The general theorem is not used as an assumption here.
https://albert.ias.edu/server/api/core/bitstreams/0e17c904-5f52-415f-9c5b-9b08f05c8c2e/content#page=51

We isolate a nonzero-vector integral by the argument of §3.4, pp. 53–55.
We use large boxes in the mixed embedding and residue classes modulo nL
in place of Poisson summation. For the mass reduction see
`CubicWeilLattice.vector_pushforward` and `HigherWeilLattice.vector_pushforward`.

The reduction `value_of_vector_pushforward` takes the pushforward as a
hypothesis. Its geometric setup is as follows. Lift a representative of
PGLₘ to GLₘ and average over the norm-one idèle classes with probability
Haar measure. Add a real central parameter t. Restrict the determinant
modulus δ to 0 ≤ log δ < 1. The shift in log δ depends on the representative,
but the slope in t is m. Both ranks use the same normalization of the center.

For m = 3, include ξ ∈ K³ − {0} if gξ is integral at every finite place.
In real coordinates of dimension d = 3[K:ℚ], normalize the mixed linear
embedding so the image of O_K³ has covolume one, and dilate the image
of gξ by δ^(-1/d). The unit-covolume lattice and measurable choices
are supplied in the normalized lattice construction.

After unfolding ξ, the intended coordinates in the ordinary group are
g = s(x) · [[1,u],[0,B]] with s(x) ∈ SL₃ carrying the first vector to x.
The two remaining columns are transformed by s(x), with determinant one.
The ratio between the GL₃ and GL₂ determinant densities is |det B|^(-1).
Over the adeles this gives δ⁻¹, and dilating x by δ^(-1/d) cancels it.
Disintegration uses the restricted product, rational stabilizer quotient
and mass-one additive row quotient. `CubicWeilUnfold.third_eq` uses
`source_mass`. The cancellation in `value_from_domains` gives `cubicWeilCovolume_three`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Set Metric Filter Module NumberField
open scoped Classical NumberField Topology ENNReal Pointwise

namespace SelmerRank.CubicWeilValue
open CubicPoint QuarticPoint CubicArchHaar CubicSiegel

section
variable {ι : Type} [Fintype ι]
variable (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]

def latticeBox (n : ℕ) : Set (ι → ℝ) := closedBall 0 n ∩ (L : Set (ι → ℝ))

omit [IsZLattice ℝ L] in
theorem latticeBox_finite (n : ℕ) : (latticeBox L n).Finite := by
  change (closedBall 0 (n:ℝ) ∩ (L.toAddSubgroup : Set (ι → ℝ))).Finite
  let : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology

omit [IsZLattice ℝ L] [DiscreteTopology L] in
theorem latticeBox_zero (n : ℕ) : (0:(ι → ℝ)) ∈ latticeBox L n :=
  ⟨by simp,L.zero_mem⟩

/-- The bound is uniform in the lattice, including in the cusp. -/
theorem latticeBox_le (n : ℕ) (hn : 0 < n) :
    Nat.card (latticeBox L n) ≤ n^Fintype.card ι * Nat.card (latticeBox L 2) := by
  let N := (nsmulAddMonoidHom (α:=L) n).range
  let Q := L ⧸ N
  have hq : Nat.card Q = n^Fintype.card ι := by
    rw [← AddSubgroup.index_eq_card,AddSubgroup.index_range_nsmul,ZLattice.rank ℝ,
      finrank_fintype_fun_eq_card]
  let : Finite Q := Nat.finite_of_card_ne_zero (by rw [hq]; positivity)
  let : Finite (latticeBox L 2) := (latticeBox_finite L 2).to_subtype
  let : Nonempty (latticeBox L n) := ⟨⟨0,latticeBox_zero L n⟩⟩
  let f : latticeBox L n → Q := fun x => QuotientAddGroup.mk' N ⟨x.val,x.property.2⟩
  let r := Function.invFun f
  have hr (x : latticeBox L n) : f (r (f x)) = f x := Function.invFun_eq ⟨x,rfl⟩
  have hex (x : latticeBox L n) :
      ∃ z : latticeBox L 2,(n:ℝ) • z.val = -(r (f x)).val + x.val := by
    have he : -(⟨(r (f x)).val,(r (f x)).property.2⟩ : L) + ⟨x.val,x.property.2⟩ ∈ N :=
      QuotientAddGroup.eq.mp (hr x)
    obtain ⟨z,hz⟩ := he
    have hz' : (n:ℝ) • z.val = -(r (f x)).val + x.val := by
      rw [Nat.cast_smul_eq_nsmul]
      exact congrArg Subtype.val hz
    refine ⟨⟨z.val,?_,z.property⟩,hz'⟩
    rw [mem_closedBall,dist_zero_right,Nat.cast_ofNat]
    have hx := x.property.1
    have hy := (r (f x)).property.1
    rw [mem_closedBall,dist_zero_right] at hx hy
    have hb : ‖(n:ℝ) • z.val‖ ≤ (n:ℝ)+n := by
      rw [hz']
      exact (norm_add_le _ _).trans (add_le_add ((norm_neg _).le.trans hy) hx)
    rw [norm_smul,Real.norm_natCast] at hb
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mp (by linarith)
  choose z hz using hex
  let e : latticeBox L n → Q × latticeBox L 2 := fun x => (f x,z x)
  have hi : Function.Injective e := by
    intro x y he
    have hf : f x = f y := congrArg Prod.fst he
    have hz' : z x = z y := congrArg Prod.snd he
    have hx := hz x
    rw [hf,hz',hz] at hx
    exact Subtype.ext (add_left_cancel hx.symm)
  rw [← hq,← Nat.card_prod]
  exact Nat.card_le_card_of_injective e hi

variable [Nonempty ι]

def boxVolume (ι : Type) [Fintype ι] : ℝ≥0∞ :=
  volume (closedBall (0:ι → ℝ) 1)

theorem boxVolume_pos (ι : Type) [Fintype ι] : 0 < boxVolume ι := by
  unfold boxVolume
  exact (measure_ball_pos volume 0 zero_lt_one).trans_le
    (measure_mono ball_subset_closedBall)

theorem boxVolume_ne_top (ι : Type) [Fintype ι] : boxVolume ι ≠ ⊤ :=
  (isCompact_closedBall _ _).measure_lt_top.ne

omit [Nonempty ι] [IsZLattice ℝ L] [DiscreteTopology L] in
theorem latticeBox_card (n : ℕ) (hn : 0 < n) :
    Nat.card (latticeBox L n) =
      Nat.card (closedBall (0:ι → ℝ) 1 ∩ (n:ℝ)⁻¹ • L : Set (ι → ℝ)) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let e : (ι → ℝ) ≃ (ι → ℝ) :=
    ⟨fun x => (n:ℝ) • x,fun x => (n:ℝ)⁻¹ • x,inv_smul_smul₀ hn'.ne',smul_inv_smul₀ hn'.ne'⟩
  symm
  apply Nat.card_congr
  refine e.subtypeEquiv fun x => ?_
  change (_ ∧ _) ↔ (n:ℝ) • x ∈ closedBall 0 (n:ℝ) ∧ (n:ℝ) • x ∈ L
  rw [Set.mem_inv_smul_set_iff₀ hn'.ne',mem_closedBall,mem_closedBall,dist_zero_right,
    dist_zero_right,norm_smul,Real.norm_natCast]
  exact and_congr (by rw [← mul_le_mul_iff_right₀ hn',mul_one]) Iff.rfl

/-- Nonzero-vector count divided by the scale to the real dimension. -/
def theta (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Nat.card (latticeBox L n):ℝ)-1) / (n:ℝ)^Fintype.card ι)

theorem theta_limit (hL : ZLattice.covolume L = 1) :
    Tendsto (theta L) atTop (𝓝 (boxVolume ι)) := by
  let e : Free.ChooseBasisIndex ℤ L ≃ ι := by
    refine Fintype.equivOfCardEq ?_
    rw [← finrank_eq_card_chooseBasisIndex,ZLattice.rank ℝ,finrank_fintype_fun_eq_card]
  let b := (Free.chooseBasis ℤ L).reindex e
  have h := ZLattice.covolume.tendsto_card_div_pow L b
    (isBounded_closedBall (x:=(0:ι→ℝ)) (r:=1)) measurableSet_closedBall
    (by rw [frontier_closedBall _ one_ne_zero,Measure.addHaar_sphere])
  rw [hL,div_one] at h
  have h' : Tendsto (fun n : ℕ => 1 / (n:ℝ)^Fintype.card ι) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact (tendsto_pow_atTop Fintype.card_pos.ne').comp
      tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
  have hc := ENNReal.tendsto_ofReal (h.sub h')
  rw [sub_zero,Measure.real_def,←show boxVolume ι = volume (closedBall (0:ι→ℝ) 1) from rfl,
    ENNReal.ofReal_toReal (boxVolume_ne_top ι)] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [theta,latticeBox_card L n hn,sub_div]

omit [Nonempty ι] in
theorem theta_bound (n : ℕ) (hn : 0 < n) :
    theta L n ≤ (2:ℝ≥0∞)^Fintype.card ι * theta L 2 + 1 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hle : (Nat.card (latticeBox L n):ℝ) ≤
      (n:ℝ)^Fintype.card ι * Nat.card (latticeBox L 2) := by
    exact_mod_cast latticeBox_le L n hn
  let : Finite (latticeBox L 2) := (latticeBox_finite L 2).to_subtype
  let : Nonempty (latticeBox L 2) := ⟨⟨_,latticeBox_zero L _⟩⟩
  have hc : (1:ℝ) ≤ Nat.card (latticeBox L 2) := by
    exact_mod_cast (Nat.card_pos (α:=latticeBox L 2))
  have he : (2:ℝ≥0∞)^Fintype.card ι * theta L 2 + 1 =
      ENNReal.ofReal (Nat.card (latticeBox L 2)) := by
    rw [theta,Nat.cast_ofNat,←ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity),mul_div_cancel₀ _ (by positivity),
      ←ENNReal.ofReal_one,←ENNReal.ofReal_add (by linarith) zero_le_one,sub_add_cancel]
  rw [he,theta]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (pow_pos hp _),mul_comm]
  exact (sub_le_self _ zero_le_one).trans hle

end

section
variable {ι : Type} [Fintype ι] [Nonempty ι] {X : Type} [MeasurableSpace X]
    (μ : Measure X) (Λ : X → Submodule ℤ (ι → ℝ))
    [∀ x,DiscreteTopology (Λ x)] [∀ x,IsZLattice ℝ (Λ x)]

/-- The nonzero-vector integral determines the total mass, even when the
measure space was not known to have finite volume. -/
theorem volume_of_theta (hL : ∀ᵐ x ∂μ, ZLattice.covolume (Λ x) = 1)
    (hm : ∀ n : ℕ, 0 < n → AEMeasurable (fun x => theta (Λ x) n) μ)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hint : ∀ n : ℕ, 0 < n → ∫⁻ x, theta (Λ x) n ∂μ = boxVolume ι * C) :
    μ univ = C := by
  let f (n : ℕ) (x : X) := theta (Λ x) (n+1)
  have he (n : ℕ) : AEMeasurable (f n) μ := hm _ (Nat.succ_pos n)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (boxVolume ι)) :=
    hL.mono fun x hx => (theta_limit (Λ x) hx).comp (tendsto_add_atTop_nat 1)
  have hf : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (boxVolume ι * C)) :=
    tendsto_const_nhds.congr (fun n => (hint (n+1) (Nat.succ_pos n)).symm)
  have hμ : μ univ ≤ C := by
    apply (ENNReal.mul_le_mul_iff_right (boxVolume_pos ι).ne' (boxVolume_ne_top ι)).mp
    rw [←lintegral_const]
    exact (lintegral_congr_ae (hlim.mono fun _ h => h.liminf_eq.symm)).trans_le
      ((lintegral_liminf_le' he).trans_eq hf.liminf_eq)
  let bound (x : X) := (2:ℝ≥0∞)^Fintype.card ι * theta (Λ x) 2 + 1
  have hb (n : ℕ) : f n ≤ᵐ[μ] bound :=
    Eventually.of_forall fun x => theta_bound (Λ x) _ (Nat.succ_pos n)
  have hfin : ∫⁻ x, bound x ∂μ ≠ ⊤ := by
    simp only [bound]
    rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ (by finiteness),
      hint 2 (by decide),lintegral_const,one_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top (boxVolume_ne_top ι) hC),
        (hμ.trans_lt (lt_top_iff_ne_top.mpr hC)).ne⟩
  have ht := tendsto_lintegral_of_dominated_convergence' (f:=fun _ => boxVolume ι) bound he hb hfin hlim
  have h := tendsto_nhds_unique ht hf
  rw [lintegral_const] at h
  exact (ENNReal.mul_right_inj (boxVolume_pos ι).ne' (boxVolume_ne_top ι)).mp h
end

section
variable {ι : Type} [Fintype ι] [Nonempty ι] {X J : Type}
    [MeasurableSpace X] [MeasurableSpace J] [Countable J]
    (μ : Measure X) (Λ : X → Submodule ℤ (ι → ℝ))
    [∀ x,DiscreteTopology (Λ x)] [∀ x,IsZLattice ℝ (Λ x)]

/-- A nonzero-vector pushforward on the full Euclidean space suffices.
The admitted set A allows the integrality conditions at finite places
to depend on the group variable. -/
theorem volume_of_pushforward (hL : ∀ᵐ x ∂μ, ZLattice.covolume (Λ x) = 1)
    {A : Set (X × J)} (ha : MeasurableSet A)
    {p : X × J → ι → ℝ} (hp : Measurable p)
    (hb : ∀ᵐ x ∂μ, BijOn (p ∘ Prod.mk x) (Prod.mk x ⁻¹' A) ((Λ x : Set (ι → ℝ)) \ {0}))
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (he : Measure.map p ((μ.prod Measure.count).restrict A) = C • volume) :
    μ univ = C := by
  let B (n : ℕ) := closedBall (0:ι → ℝ) (n:ℝ)
  let S (n : ℕ) := p ⁻¹' B n ∩ A
  have hs (n : ℕ) : MeasurableSet (S n) := (measurableSet_closedBall.preimage hp).inter ha
  let T (n : ℕ) (x : X) := Measure.count (Prod.mk x ⁻¹' S n)
  have ht (n : ℕ) : Measurable (T n) := measurable_measure_prodMk_left (hs n)
  have htheta (n : ℕ) (hn : 0 < n) : (fun x => theta (Λ x) n) =ᵐ[μ]
      (fun x => T n x / (n:ℝ≥0∞)^Fintype.card ι) := by
    filter_upwards [hb] with x hx
    have hf : BijOn (p ∘ Prod.mk x) (Prod.mk x ⁻¹' S n)
        (latticeBox (Λ x) n \ {0}) := by
      have hf := hx.inter_mapsTo (mapsTo_preimage (p ∘ Prod.mk x) (B n)) inter_subset_right
      rw [inter_comm,inter_comm _ (B n),← inter_sdiff_assoc] at hf
      exact hf
    have hfin := hf.finite_iff_finite.mpr (latticeBox_finite (Λ x) n).sdiff
    have hc := ncard_sdiff_singleton_add_one (latticeBox_zero (Λ x) n)
      (latticeBox_finite (Λ x) n)
    unfold T
    rw [Measure.count_apply_finite' hfin (measurable_prodMk_left (hs n)),
      ← ncard_eq_toFinset_card _ hfin,hf.ncard_eq,theta,Nat.card_coe_set_eq,←hc,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right,ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  refine volume_of_theta μ Λ hL (fun n hn =>
    ((ht n).div_const _).aemeasurable.congr (htheta n hn).symm) C hC ?_
  intro n hn
  have hi : ∫⁻ x, T n x ∂μ = C * (ENNReal.ofReal ((n:ℝ)^Fintype.card ι) * boxVolume ι) := by
    have he' := congrArg (fun η : Measure (ι → ℝ) => η (B n)) he
    rw [Measure.map_apply hp measurableSet_closedBall,Measure.restrict_apply (measurableSet_closedBall.preimage hp)
      (s:=A),Measure.smul_apply,smul_eq_mul] at he'
    rw [show (∫⁻ x, T n x ∂μ) = μ.prod Measure.count (S n) from
      (Measure.prod_apply (hs n)).symm,he']
    unfold B boxVolume
    rw [Measure.addHaar_closedBall volume _ (by positivity),finrank_fintype_fun_eq_card,
      Measure.addHaar_closedBall volume _ zero_le_one,one_pow,ENNReal.ofReal_one,one_mul]
  rw [lintegral_congr_ae (htheta n hn)]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (ht n),hi,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
    mul_comm _ (boxVolume ι),←mul_assoc,← div_eq_mul_inv,
    ENNReal.mul_div_cancel_right (by positivity) (by finiteness),mul_comm]
end

section
variable {K : Type} [Field K] [NumberField K]

/-- An exact section of the PGL₂ quotient only needs discreteness. -/
theorem quartic_domain_exists (K : Type) [Field K] [NumberField K] :
    ∃ D : Set (QuarticWeilGroup K), MeasurableSet D ∧ quarticWeilRepresentativeSet D := by
  have h (q : QuarticAdelicClass K) : ∃ E : Set (QuarticArchGroup K), MeasurableSet E ∧
      ∀ x, ∃! t : quarticBetaArchGroup q, t.val*x ∈ E := by
    let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
    let := quarticBetaArchGroup_countable q
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (quarticBetaArchGroup q)
    exact ⟨_,subgroupFundamentalSet_measurable (quarticBetaArchGroup q) U hU,
      subgroupFundamentalSet_existsUnique (quarticBetaArchGroup q) U hcov hsep⟩
  choose E hm hu using h
  exact ⟨quarticWeilDomain E,quarticWeilDomain_measurable E hm,quarticWeilDomain_exact E hu⟩

abbrev Index (K : Type) [Field K] [NumberField K] := Fin (3*finrank ℚ K)

instance indexNonempty : Nonempty (Index K) :=
  Fin.pos_iff_nonempty.mp (Nat.mul_pos (by decide) (finrank_pos (R:=ℚ) (M:=K)))

variable {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]

def centralMeasure (D : Set (CubicWeilGroup K)) : Measure (CubicWeilGroup K × Y) :=
  ((cubicWeilTamagawaMeasure K).restrict D).prod ν

theorem centralMeasure_mass {D : Set (CubicWeilGroup K)} (hm : MeasurableSet D)
    (hd : cubicWeilRepresentativeSet D) :
    centralMeasure ν D univ = cubicWeilCovolume K := by
  rw [centralMeasure,← Set.univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,
    measure_univ,mul_one,hd.mass hm]

/-- The auxiliary probability space averages the central variable. In GLₘ
coordinates, log |det| has slope m along the center. After canceling the
common mass of a unit log interval in the idèle class group the relative
Jacobian is 3/2. The vector unfolding and its measurability are hypotheses
of this reduction. -/
theorem value_of_unfolding (hW : WeilPGL2Input K)
    {E : Set (QuarticWeilGroup K)} (he : MeasurableSet E) (he' : quarticWeilRepresentativeSet E)
    {D : Set (CubicWeilGroup K)} (hd : MeasurableSet D) (hd' : cubicWeilRepresentativeSet D)
    (Λ : CubicWeilGroup K × Y → Submodule ℤ (Index K → ℝ))
    [∀ x,DiscreteTopology (Λ x)] [∀ x,IsZLattice ℝ (Λ x)]
    (hL : ∀ᵐ x ∂centralMeasure ν D, ZLattice.covolume (Λ x) = 1)
    (hm : ∀ n : ℕ, 0 < n → AEMeasurable (fun x => theta (Λ x) n) (centralMeasure ν D))
    (hint : ∀ n : ℕ, 0 < n → ∫⁻ x, theta (Λ x) n ∂centralMeasure ν D =
      boxVolume (Index K) * (3 / 2 * quarticWeilTamagawaMeasure K E)) :
    cubicWeilCovolume K = 3 := by
  rw [← centralMeasure_mass ν hd hd']
  apply volume_of_theta _ Λ hL hm 3 (by finiteness)
  intro n hn
  rw [hint n hn,hW E he he',ENNReal.div_mul_cancel (by norm_num) (by finiteness)]
end

section
variable {X : Type} [MeasurableSpace X]

/-- The determinant condition on a central log-coordinate, with an arbitrary
measurable shift coming from the choice of a projective representative. -/
def logSlice (m : ℕ) (a : X → ℝ) : Set (X × ℝ) :=
  (fun x => a x.1 + m*x.2) ⁻¹' Ico 0 1

def logMeasure (m : ℕ) (μ : Measure X) (a : X → ℝ) : Measure (X × ℝ) :=
  (μ.prod volume).restrict (logSlice m a)

theorem logMeasure_mass (m : ℕ) (hm : 0 < m) (μ : Measure X)
    (a : X → ℝ) (ha : Measurable a) :
    logMeasure m μ a univ = (m:ℝ≥0∞)⁻¹ * μ univ := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hs : MeasurableSet (logSlice m a) :=
    measurableSet_Ico.preimage ((ha.comp measurable_fst).add (measurable_snd.const_mul _))
  have hi (x : X) : Prod.mk x ⁻¹' logSlice m a = Ico (-a x / m) ((1-a x) / m) := by
    ext t
    change (0 ≤ a x + (m:ℝ)*t ∧ a x + (m:ℝ)*t < 1) ↔ (_ ≤ t ∧ t < _)
    rw [div_le_iff₀ hp,lt_div_iff₀ hp]
    constructor <;> intro h <;> constructor <;> linarith
  have hv (x : X) : volume (Prod.mk x ⁻¹' logSlice m a) = (m:ℝ≥0∞)⁻¹ := by
    rw [hi,Real.volume_Ico,←sub_div,sub_neg_eq_add,sub_add_cancel,one_div,
      ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast]
  rw [logMeasure,Measure.restrict_apply_univ,Measure.prod_apply hs]
  simp_rw [hv,lintegral_const]
end

section
variable {K : Type} [Field K] [NumberField K]
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]

abbrev RationalVectors (K : Type) [Field K] := {z : Fin 3 → K // z ≠ 0}
local instance vectorsMeasurable : MeasurableSpace (RationalVectors K) := ⊤
local instance vectorsCountable : Countable (RationalVectors K) := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  infer_instance

abbrev CubicLift (K Y : Type) [Field K] [NumberField K] :=
  (CubicWeilGroup K × Y) × ℝ

def cubicLiftMeasure (D : Set (CubicWeilGroup K)) (a : CubicWeilGroup K × Y → ℝ) :
    Measure (CubicLift K Y) :=
  logMeasure 3 (centralMeasure ν D) a

def quarticLiftMeasure (E : Set (QuarticWeilGroup K)) (b : QuarticWeilGroup K × Y → ℝ) :
    Measure ((QuarticWeilGroup K × Y) × ℝ) :=
  logMeasure 2 (((quarticWeilTamagawaMeasure K).restrict E).prod ν) b

theorem cubicLiftMeasure_mass {D : Set (CubicWeilGroup K)} (hd : MeasurableSet D)
    (hd' : cubicWeilRepresentativeSet D) {a : CubicWeilGroup K × Y → ℝ} (ha : Measurable a) :
    cubicLiftMeasure ν D a univ = (3:ℝ≥0∞)⁻¹ * cubicWeilCovolume K := by
  rw [cubicLiftMeasure,logMeasure_mass _ (by decide) _ _ ha,centralMeasure_mass ν hd hd',Nat.cast_ofNat]

theorem quarticLiftMeasure_mass (hW : WeilPGL2Input K)
    {E : Set (QuarticWeilGroup K)} (he : MeasurableSet E) (he' : quarticWeilRepresentativeSet E)
    {b : QuarticWeilGroup K × Y → ℝ} (hb : Measurable b) :
    quarticLiftMeasure ν E b univ = 1 := by
  rw [quarticLiftMeasure,logMeasure_mass _ (by decide) _ _ hb,← Set.univ_prod_univ,
    Measure.prod_prod,Measure.restrict_apply_univ,measure_univ,mul_one,hW E he he',
    Nat.cast_ofNat,ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]

/-- A reduction to the GL₃ nonzero-vector pushforward. Here Y is intended
to parametrize the norm-one central idèle classes, with probability Haar
measure. The same auxiliary probability and unit log interval occur on
both sides. The hypothesis `hpush` is the identity on the lifted measure. -/
theorem value_of_vector_pushforward (hW : WeilPGL2Input K)
    {E : Set (QuarticWeilGroup K)} (he : MeasurableSet E) (he' : quarticWeilRepresentativeSet E)
    {D : Set (CubicWeilGroup K)} (hd : MeasurableSet D) (hd' : cubicWeilRepresentativeSet D)
    {a : CubicWeilGroup K × Y → ℝ} (ha : Measurable a)
    {b : QuarticWeilGroup K × Y → ℝ} (hb : Measurable b)
    (Λ : CubicLift K Y → Submodule ℤ (Index K → ℝ))
    [∀ x,DiscreteTopology (Λ x)] [∀ x,IsZLattice ℝ (Λ x)]
    (hL : ∀ᵐ x ∂cubicLiftMeasure ν D a, ZLattice.covolume (Λ x) = 1)
    {A : Set (CubicLift K Y × RationalVectors K)} (hA : MeasurableSet A)
    {p : CubicLift K Y × RationalVectors K → Index K → ℝ} (hp : Measurable p)
    (hvec : ∀ᵐ x ∂cubicLiftMeasure ν D a,
      BijOn (p ∘ Prod.mk x) (Prod.mk x ⁻¹' A) ((Λ x : Set (Index K → ℝ)) \ {0}))
    (hpush : Measure.map p (((cubicLiftMeasure ν D a).prod Measure.count).restrict A) =
      quarticLiftMeasure ν E b univ • volume) :
    cubicWeilCovolume K = 3 := by
  have ht := quarticLiftMeasure_mass ν hW he he' hb
  have hm := volume_of_pushforward _ Λ hL hA hp hvec _ (by rw [ht]; exact ENNReal.one_ne_top) hpush
  rw [ht,cubicLiftMeasure_mass ν hd hd' ha] at hm
  calc
    cubicWeilCovolume K = 3 * ((3:ℝ≥0∞)⁻¹ * cubicWeilCovolume K) := by
      rw [←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_mul]
    _ = 3 := by rw [hm,mul_one]

end

end SelmerRank.CubicWeilValue
