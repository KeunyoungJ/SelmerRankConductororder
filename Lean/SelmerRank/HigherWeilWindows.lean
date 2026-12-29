import SelmerRank.HigherWeilClasses
import SelmerRank.CubicWeilThree

/-! Independence of the determinant window mass under changes of
measurable representatives and central dilations. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5800
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.CubicWeilUnfold
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint SelmerRank.CubicPoint
open SelmerRank.HigherWeilClasses
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilWindows
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar

def mass (K : Type) [Field K] [NumberField K] (m : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∑' q : Q m K, archGauge K m (D q ∩ window (A q) r)

structure System (K : Type) [Field K] [NumberField K] (m : ℕ) (ι : Type) where
  tuple : ι → Ideals m K
  domain : ι → Set (Arch m K)
  measurable : ∀ i, MeasurableSet (domain i)
  regular : ∀ i, ∀ {G}, G ∈ domain i → Regular G
  exact_ae : ∀ I : Ideals m K, ∀ᵐ G ∂archGauge K m, Regular G →
    ∃! z : ι × GL (Fin m) K, Arrow I (tuple z.1) z.2 ∧ right z.2 G ∈ domain z.1

def canonical (K : Type) [Field K] [NumberField K] (m : ℕ) : System K m (Q m K) where
  tuple := A
  domain := D
  measurable := D_measurable
  regular := D_regular
  exact_ae I := Eventually.of_forall (exact_selector I)

theorem modulus_right (g : GL (Fin m) K) (G : Arch m K) :
    modulus (right g G) = modulus G * |(Algebra.norm ℚ g.val.det : ℝ)| := by
  rw [←Rat.cast_abs,←InfiniteAdeleRing.coe_norm_eq_abs_norm,InfiniteAdeleRing.norm_def,
    modulus,modulus,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  change ‖(Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val).det‖ ^ _ =
    _ * ‖algebraMap K v.Completion g.val.det‖ ^ _
  rw [Matrix.det_mul, norm_mul,mul_pow]
  exact congrArg (fun y : v.Completion => ‖(Matrix.of (G v)).det‖ ^ v.mult * ‖y‖ ^ v.mult)
    ((algebraMap K v.Completion).map_det _).symm

theorem right_window {I J : Ideals m K} {g : GL (Fin m) K} (h : Arrow I J g)
    (G : Arch m K) (r : ℝ) : right g G ∈ window J r ↔ G ∈ window I r := by
  simp only [window,mem_ofPred_eq,modulus_right,←h.norm]
  simp only [mul_assoc,mul_comm,mul_left_comm]

namespace System
variable {ι κ : Type} (S : System K m ι) (T : System K m κ)

def total (r : ℝ) := ∑' i, archGauge K m (S.domain i ∩ window (S.tuple i) r)

def part (r : ℝ) (i : ι) (j : κ) (g : GL (Fin m) K) : Set (Arch m K) :=
  {G | G ∈ S.domain i ∩ window (S.tuple i) r ∧ Arrow (S.tuple i) (T.tuple j) g ∧
    right g G ∈ T.domain j}

theorem part_measurable (r : ℝ) (i : ι) (j : κ) (g : GL (Fin m) K) :
    MeasurableSet (part S T r i j g) :=
  ((S.measurable i).inter (window_measurable _ _)).inter
    ((MeasurableSet.const _).inter ((T.measurable j).preimage (right_preserving g).measurable))

theorem part_preimage (r : ℝ) (i : ι) (j : κ) (g : GL (Fin m) K) :
    part S T r i j g = right g ⁻¹' part T S r j i g⁻¹ := by
  ext G
  simp only [part,mem_ofPred_eq,mem_preimage,right_mul,mul_inv_cancel,right_one,mem_inter_iff]
  constructor
  · rintro ⟨⟨hS,hw⟩,hg,hT⟩
    exact ⟨⟨hT,(right_window hg G r).mpr hw⟩,hg.inv,hS⟩
  · rintro ⟨⟨hT,hw⟩,hg,hS⟩
    have h : Arrow (S.tuple i) (T.tuple j) g := by simpa only [inv_inv] using hg.inv
    exact ⟨⟨hS,(right_window h G r).mp hw⟩,h,hT⟩

theorem expand [Countable κ] (r : ℝ) (i : ι) :
    archGauge K m (S.domain i ∩ window (S.tuple i) r) =
      ∑' j, ∑' g, archGauge K m (part S T r i j g) := by
  let : Countable (GL (Fin m) K) := countable_GL K m
  let P := S.domain i ∩ window (S.tuple i) r
  let B (z : κ × GL (Fin m) K) := part S T r i z.1 z.2
  have hp : MeasurableSet P := (S.measurable i).inter (window_measurable _ _)
  have hb (z) : MeasurableSet (B z) := part_measurable S T r i z.1 z.2
  rw [←ENNReal.tsum_prod]
  change archGauge K m P = ∑' z, archGauge K m (B z)
  have he (X : Set (Arch m K)) (hX : MeasurableSet X) :
      archGauge K m X = ∫⁻ G, X.indicator (fun _ => (1:ℝ≥0∞)) G ∂archGauge K m := by
    rw [lintegral_indicator hX]
    simp
  rw [he P hp]
  simp_rw [he (B _) (hb _)]
  rw [←lintegral_tsum (fun z => (measurable_const.indicator (hb z)).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [T.exact_ae (S.tuple i)] with G hG
  by_cases hx : G ∈ P
  · obtain ⟨z,hz,hu⟩ := hG (S.regular i hx.1)
    have hh : G ∈ B z := ⟨hx,hz⟩
    rw [tsum_eq_single z (fun y hy => indicator_of_notMem
      (fun h : G ∈ B y => hy (hu y h.2)) _),indicator_of_mem hx,indicator_of_mem hh]
  · have hh (z) : G ∉ B z := fun h => hx h.1
    simp [indicator_of_notMem hx,indicator_of_notMem (hh _)]


theorem compare [Countable ι] [Countable κ] (r : ℝ) : S.total r = T.total r := by
  unfold total
  simp_rw [expand S T r,expand T S r]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  calc
    _ = ∑' g : GL (Fin m) K, archGauge K m (part T S r j i g⁻¹) := by
      refine tsum_congr fun g => ?_
      rw [part_preimage S T]
      exact (right_preserving g).measure_preimage (part_measurable T S r j i g⁻¹).nullMeasurableSet
    _ = _ := (Equiv.inv (GL (Fin m) K)).tsum_eq (fun g => archGauge K m (part T S r j i g))
end System

theorem scale_preserving (z : CubicWeilUnit.Space K) (hz : CubicWeilUnit.Regular z) :
    MeasurePreserving (scaleArch (m:=m) z) (archGauge K m) (archGauge K m) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge m v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let g (v : InfinitePlace K) : GL (Fin m) v.Completion :=
    GeneralLinearGroup.scalar (Fin m) (Units.mk0 (z v) (hz v))
  have he : scaleArch (m:=m) z = Pi.map (fun v => rightAt v (g v)) := by
    funext G v i j
    change z v * G v i j = (Matrix.of (G v) * (g v).val) i j
    simp [g,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.mul_diagonal,mul_comm]
  rw [he]
  exact measurePreserving_pi _ _ (f:=fun v => rightAt v (g v)) (fun v => rightAt_preserving v _)

omit [NumberField K] in
theorem regular_scale {z : CubicWeilUnit.Space K} (hz : CubicWeilUnit.Regular z) (G : Arch m K) :
    Regular (scaleArch z G) ↔ Regular G := by
  have he (v : InfinitePlace K) : Matrix.of (scaleArch z G v) = z v • Matrix.of (G v) := rfl
  simp only [Regular,he,Matrix.det_smul,Fintype.card_fin,mul_ne_zero_iff]
  exact ⟨fun h v => (h v).2,fun h v => ⟨pow_ne_zero _ (hz v),h v⟩⟩

omit [NumberField K] in
theorem scale_right (z : CubicWeilUnit.Space K) (g : GL (Fin m) K) (G : Arch m K) :
    scaleArch z (right g G) = right g (scaleArch z G) := by
  funext v i j
  change z v * (Matrix.of (G v) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val) i j =
    ((z v • Matrix.of (G v)) * (GeneralLinearGroup.map (algebraMap K v.Completion) g).val) i j
  rw [smul_mul_assoc]
  rfl

def scaled (K : Type) [Field K] [NumberField K] (m : ℕ) {z : CubicWeilUnit.Space K}
    (hz : CubicWeilUnit.Regular z) : System K m (Q m K) where
  tuple := A
  domain := fun q => scaleArch z ⁻¹' D q
  measurable q := (D_measurable q).preimage (scale_preserving z hz).measurable
  regular q G h := (regular_scale hz G).mp (D_regular q h)
  exact_ae I := Eventually.of_forall fun G hG => by
    simp only [mem_preimage,scale_right]
    exact exact_selector I _ ((regular_scale hz G).mpr hG)

theorem mass_shift (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) :
    mass K m r = mass K m 1 := by
  let z := CubicWeilUnit.dilation (K:=K) (Real.log r / m)
  have hz : CubicWeilUnit.Regular z := CubicWeilUnit.dilation_regular _
  have he (q : Q m K) : scaleArch z ⁻¹' (D q ∩ window (A q) 1) =
      (scaleArch z ⁻¹' D q) ∩ window (A q) r := by
    ext G
    simp only [mem_preimage,mem_inter_iff]
    apply and_congr_right
    intro h
    have hG := D_regular q h
    have h₀ : 0 < (∏ i, CubicWeilFinite.norm (A q i)) * modulus G :=
      mul_pos (Finset.prod_pos fun _ _ => CubicWeilFinite.norm_pos _)
        (modulus_pos ((regular_scale hz G).mp hG))
    have h₁ : (m:ℝ) * CubicWeilUnit.logNorm z = Real.log r := by
      rw [show CubicWeilUnit.logNorm z = _ from CubicWeilUnit.dilation_log _,
        mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    simp only [window,mem_ofPred_eq]
    rw [log_scaleArch (A q) (by norm_num : (0:ℝ) < 1) hz G hG,h₁,
      one_mul,mul_assoc r,Real.log_mul hr.ne' h₀.ne',add_comm (Real.log r)]
  refine (System.compare (canonical K m) (scaled K m hz) r).trans ?_
  refine tsum_congr fun q => ?_
  change archGauge K m ((scaleArch z ⁻¹' D q) ∩ window (A q) r) = _
  rw [←he q]
  exact (scale_preserving z hz).measure_preimage
    ((D_measurable q).inter (window_measurable _ _)).nullMeasurableSet

def cubic (F : Family₃ K) (hF : ∀ q, MeasurableSet (F q)) (hE : exact₃ F) :
    System K 3 (CubicAdelicClass K × Cl K) where
  tuple := fun p => tuple₃ p.1 p.2
  domain := fun p => D₃ F p.1
  measurable p := D₃_measurable F hF p.1
  regular _ _ h := h.1
  exact_ae I := by
    filter_upwards [generic_ae (K:=K) (2 : Fin 3)] with G hG
    intro _
    obtain ⟨q,c,g,hg⟩ := cover₃ I
    obtain ⟨d,t,ht,hm⟩ := D₃_cover F hE q c _ (hG.right g)
    rw [right_mul] at hm
    refine ⟨((q,d),g*t),⟨hg.mul ht,hm⟩,?_⟩
    rintro ⟨⟨q',d'⟩,b⟩ ⟨hb,hmb⟩
    have h := (hg.mul ht).inv.mul hb
    obtain ⟨eqQ,eqC,eqG⟩ := D₃_unique F hE h hm (by rw [right_mul,mul_inv_cancel_left]; exact hmb)
    exact Prod.ext (Prod.ext eqQ.symm eqC.symm) (inv_mul_eq_one.mp eqG).symm

theorem mass_three (hW : WeilPGL2Input K) :
    ENNReal.ofReal (∏' v : FinitePrime K, specialLinearFactor (primeNorm v) 3) * mass K 3 1 =
      classMass K * scalar K ^ 8 := by
  have hf (q : CubicAdelicClass K) : ∃ D : Set (CubicArchGroup K), MeasurableSet D ∧
      ∀ x, ∃! t : cubicBetaArchGroup (cubicAdelicNormalizedBeta q), t.val*x ∈ D := by
    let Γ := cubicBetaArchGroup (cubicAdelicNormalizedBeta q)
    let : DiscreteTopology Γ := cubicBetaArchGroup_discrete _
    let : Countable Γ := cubicBetaArchGroup_countable _
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows Γ
    exact ⟨_,subgroupFundamentalSet_measurable Γ U hU,
      subgroupFundamentalSet_existsUnique Γ U hcov hsep⟩
  have hh (q : QuarticAdelicClass K) : ∃ D : Set (QuarticArchGroup K), MeasurableSet D ∧
      ∀ x, ∃! t : quarticBetaArchGroup q, t.val*x ∈ D := by
    let : DiscreteTopology (quarticBetaArchGroup q) := quarticBetaArchGroup_discrete q
    let := quarticBetaArchGroup_countable q
    obtain ⟨U,hU,hcov,hsep⟩ := discreteSubgroup_countable_windows (quarticBetaArchGroup q)
    exact ⟨_,subgroupFundamentalSet_measurable (quarticBetaArchGroup q) U hU,
      subgroupFundamentalSet_existsUnique (quarticBetaArchGroup q) U hcov hsep⟩
  choose F hmF huF using hf
  choose H hmH huH using hh
  let : Finite (CubicAdelicClass K) := cubicAdelicClass_finite
  have he : mass K 3 1 = resultMass H := by
    refine (System.compare (canonical K 3) (cubic F hmF huF) 1).trans ?_
    apply (ENNReal.mul_right_inj (pow_ne_zero 8 (correction_nonzero (K:=K)))
      (ENNReal.pow_ne_top correction_finite)).mp
    rw [third_eq hW F H hmF hmH huF huH]
    have h := sum_D₃_window F hmF (by norm_num : (0:ℝ) < 1)
    change correction K ^ 8 * (cubic F hmF huF).total 1 = _ at h
    rw [h]
    unfold classMass thirdMass
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he]
  exact result_eq hW H hmH huH

end SelmerRank.HigherWeilWindows
