import SelmerRank.HigherWeilOrdinary
import SelmerRank.HigherWeilReduction

/-! An exact adelic selector and its determinant strips. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
noncomputable section
open MeasureTheory Matrix Set Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open SelmerRank.CubicWeilFinite SelmerRank.CubicWeilArch SelmerRank.CubicWeilUnfold
open SelmerRank.QuarticArchChart SelmerRank.QuarticPoint SelmerRank.CubicPoint
open SelmerRank.HigherWeilClasses
open scoped Classical MatrixGroups NumberField ENNReal Topology

namespace SelmerRank.HigherWeilOrdinary
open PfaffianWeilLocal PfaffianWeilAdeles PfaffianWeilTorus WeilExtension
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
  completionProper completionCharZero mixedPlaceVolume_haar


theorem frame_exists (t : Data m K) (ht : ∀ᶠ v in cofinite, t v = 1) :
    ∃ I : Ideals m K, Frame I (t⁻¹) := by
  let a (i : Fin m) : TorusF K := RestrictedProduct.mk (fun v => t v i) (by
    filter_upwards [ht] with v hv
    rw [hv]
    exact (PfaffianWeilLocal.unit v).one_mem)
  refine ⟨fun i => ideal (a i),fun v i => ?_,ht.mono fun v hv => by simp [hv]⟩
  change localValuation v (((a i v)⁻¹).val) = _
  rw [Units.val_inv_eq_inv_val,map_inv₀,ideal_value,WithZero.exp_neg]

theorem finite_cover (x : OrdinaryF K m) :
    ∃ (I : Ideals m K) (g : GL (Fin m) K), x * (δOrdinary K m g).2 ∈ coset I := by
  obtain ⟨t,ht,g,hg⟩ := HigherWeilReduction.finite_diagonal (fun v => x v) x.2
  obtain ⟨I,hI⟩ := frame_exists t ht
  refine ⟨I,g,(coset_mem I _).mpr fun v => ?_⟩
  have h := (mem_ordinary v _).mpr
    ((arrow_iff_relative hI (canonical_frame I)).mp (Arrow.one I) v)
  have he : diag (t⁻¹ v) = (diag (t v))⁻¹ := Units.ext rfl
  rw [relative,he,inv_inv,map_one,mul_one] at h
  have hx := (ordinary v m).mul_mem (hg v) h
  rw [mul_assoc _ ((diag (t v))⁻¹),inv_mul_cancel_left] at hx
  exact hx

theorem representative_cover (x : OrdinaryF K m) :
    ∃ (q : Q m K) (g : GL (Fin m) K), x * (δOrdinary K m g).2 ∈ coset (A q) := by
  obtain ⟨I,g,hg⟩ := finite_cover x
  obtain ⟨q,h,hh⟩ := HigherWeilClasses.cover I
  exact ⟨q,g*h,by rw [map_mul,Prod.snd_mul,←mul_assoc]; exact (coset_arrow hg h).mpr hh⟩

def piece (q : Q m K) : Set (Ordinary K m) := (rows ⁻¹' D q) ×ˢ coset (A q)

def domain (K : Type) [Field K] [NumberField K] (m : ℕ) : Set (Ordinary K m) :=
  ⋃ q : Q m K, piece q

theorem piece_measurable (q : Q m K) : MeasurableSet (piece q) :=
  ((D_measurable q).preimage rows_measurable).prod (coset_open (A q)).measurableSet

theorem domain_measurable : MeasurableSet (domain K m) :=
  MeasurableSet.iUnion piece_measurable

theorem piece_disjoint : Pairwise (fun q r : Q m K => Disjoint (piece q) (piece r)) := by
  intro q r h
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (HigherWeilClasses.unique ((coset_arrow (J:=A r) hx.2 1).mp (by
    rw [map_one,Prod.snd_one,mul_one]
    exact hy.2)))

theorem domain_exact (K : Type) [Field K] [NumberField K] (m : ℕ) :
    RightDomain (δOrdinary K m) (domain K m) := by
  intro x
  obtain ⟨I,g,hg⟩ := finite_cover x.2
  let y := x * δOrdinary K m g
  have hy : y.2 ∈ coset I := hg
  obtain ⟨⟨q,h⟩,⟨ha,hd⟩,hu⟩ := exact_selector I (rows y.1) (rows_regular y.1)
  refine ⟨g*h,?_,?_⟩
  · change x * δOrdinary K m (g*h) ∈ domain K m
    rw [map_mul,←mul_assoc]
    refine mem_iUnion.mpr ⟨q,?_,(coset_arrow hy h).mpr ha⟩
    change rows (y.1 * (δOrdinary K m h).1) ∈ D q
    rw [rows_mul]
    exact hd
  · intro b hb
    obtain ⟨q',hb⟩ := mem_iUnion.mp hb
    have he : y * δOrdinary K m (g⁻¹ * b) = x * δOrdinary K m b := by
      rw [map_mul,map_inv]
      unfold y
      group
    rw [←he] at hb
    have ht := hu (q',g⁻¹*b) ⟨(coset_arrow hy _).mp hb.2,by
      rw [←rows_mul]
      exact hb.1⟩
    have h' : g⁻¹*b = h := congrArg Prod.snd ht
    rw [←h',mul_inv_cancel_left]

theorem prod_count (I : Ideals m K) (v : FinitePrime K) (S : Finset (Fin m)) :
    FractionalIdeal.count K v (∏ i ∈ S, I i).val =
      ∑ i ∈ S, FractionalIdeal.count K v (I i).val := by
  induction S using Finset.induction_on with
  | empty => simp [FractionalIdeal.count_one]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Units.val_mul,FractionalIdeal.count_mul K v (I i).ne_zero
      (∏ j ∈ S, I j).ne_zero,ih,Finset.sum_insert hi]

theorem prod_norm (I : Ideals m K) :
    CubicWeilFinite.norm (∏ i, I i) = ∏ i, CubicWeilFinite.norm (I i) := by
  have hp : (∏ i, I i).val = ∏ i, (I i).val := map_prod (Units.coeHom _) I _
  simp only [CubicWeilFinite.norm,hp,map_prod,Rat.cast_prod]

theorem ideal_base (I : Ideals m K) : ideal (detF K m (base I)) = ∏ i, I i := by
  apply ideal_eq
  intro v
  change localValuation v (((diag (canonical I v))⁻¹).val.det) = _
  rw [diag_inv_val,Matrix.det_diagonal,map_prod,prod_count]
  simp only [Units.val_inv_eq_inv_val,map_inv₀,(canonical_frame I).value,WithZero.exp_neg,inv_inv]
  generalize (Finset.univ : Finset (Fin m)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,WithZero.exp_add,ih]

theorem ideal_coset {I : Ideals m K} {x : OrdinaryF K m} (hx : x ∈ coset I) :
    ideal (detF K m x) = ∏ i, I i := by
  have h : ideal (detF K m (x * (base I)⁻¹)) = 1 := (ideal_one _).mpr
    (fun v => ((mem_ordinary v _).mp (hx v)).2)
  calc
    _ = ideal (detF K m (x * (base I)⁻¹ * base I)) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul,ideal_mul,h,one_mul,ideal_base]

theorem piece_strip (q : Q m K) (a : ℝ) :
    HigherWeilPair.strip (piece q) logDet 1 a =
      (rows ⁻¹' (D q ∩ window (A q) (Real.exp a))) ×ˢ coset (A q) := by
  ext x
  simp only [HigherWeilPair.mem_strip,piece,mem_prod,mem_preimage,mem_inter_iff,Nat.cast_one,one_mul]
  by_cases hx : x.2 ∈ coset (A q)
  · have h₀ : 0 < ∏ i, CubicWeilFinite.norm (A q i) := Finset.prod_pos fun _ _ =>
      CubicWeilFinite.norm_pos _
    have hm := modulus_pos (rows_regular x.1)
    simp only [hx,and_true,logDet_eq,ideal_coset hx,prod_norm,window,mem_ofPred_eq]
    rw [Real.log_mul (mul_pos (Real.exp_pos _) h₀).ne' hm.ne',
      Real.log_mul (Real.exp_pos _).ne' h₀.ne',Real.log_exp,add_comm (Real.log (modulus _)),
      add_assoc]
  · simp [hx]

theorem strip_eq (a : ℝ) :
    HigherWeilPair.strip (domain K m) logDet 1 a =
      ⋃ q : Q m K, HigherWeilPair.strip (piece q) logDet 1 a := by
  simp only [HigherWeilPair.strip,domain,iUnion_inter]

theorem strip_mass_of_product (hm : 0 < m) (a : ℝ)
    (μ : Measure (Infinite K m)) (ν : Measure (OrdinaryF K m)) [SFinite ν]
    (hμ : MeasurePreserving rows μ (archGauge K m)) (hν : ∀ I : Ideals m K, ν (coset I) = 1) :
    μ.prod ν (HigherWeilPair.strip (domain K m) logDet 1 a) = HigherWeilWindows.mass K m 1 := by
  have hd : Pairwise (fun q r : Q m K => Disjoint
      (HigherWeilPair.strip (piece q) logDet 1 a) (HigherWeilPair.strip (piece r) logDet 1 a)) :=
    fun _ _ h => (piece_disjoint h).mono inter_subset_left inter_subset_left
  rw [←HigherWeilWindows.mass_shift m hm (Real.exp a) (Real.exp_pos a),strip_eq,
    measure_iUnion hd
      (fun q => HigherWeilPair.strip_measurable (piece_measurable q) logDet_measurable _ _)]
  refine tsum_congr fun q => ?_
  rw [piece_strip,Measure.prod_prod,hν,mul_one,
    hμ.measure_preimage ((D_measurable q).inter (window_measurable _ _)).nullMeasurableSet]

def finiteCompact (K : Type) [Field K] [NumberField K] (m : ℕ) :
    TopologicalSpace.PositiveCompacts (OrdinaryF K m) :=
  ⟨⟨(ordinaryU K m : Set (OrdinaryF K m)),ordinaryU_compact K m⟩,
    by rw [(ordinaryU_open K m).interior_eq]; exact ⟨1,(ordinaryU K m).one_mem⟩⟩

def finiteHaar (K : Type) [Field K] [NumberField K] (m : ℕ) : Measure (OrdinaryF K m) :=
  (Measure.haarMeasure (finiteCompact K m)).inv

instance finiteHaar_right : (finiteHaar K m).IsMulRightInvariant := by
  unfold finiteHaar
  infer_instance

theorem finiteHaar_self : finiteHaar K m (ordinaryU K m : Set (OrdinaryF K m)) = 1 := by
  rw [finiteHaar,Measure.inv_apply]
  have he : (ordinaryU K m : Set (OrdinaryF K m))⁻¹ = ordinaryU K m :=
    Set.ext (fun _ => (ordinaryU K m).inv_mem_iff)
  rw [he]
  exact Measure.haarMeasure_self (K₀:=finiteCompact K m)

theorem finiteHaar_coset (I : Ideals m K) : finiteHaar K m (coset I) = 1 :=
  ((measurePreserving_mul_right (finiteHaar K m) (base I)⁻¹).measure_preimage
    (ordinaryU_open K m).measurableSet.nullMeasurableSet).trans finiteHaar_self

instance finiteHaar_sigma : SigmaFinite (finiteHaar K m) := by
  let : Countable (GL (Fin m) K) := countable_GL K m
  let U (z : Q m K × GL (Fin m) K) :=
    (fun x => x * (δOrdinary K m z.2).2) ⁻¹' coset (A z.1)
  refine Measure.sigmaFinite_of_countable (Set.countable_range U) ?_ ?_
  · rintro _ ⟨z,rfl⟩
    dsimp only [U]
    rw [(measurePreserving_mul_right (finiteHaar K m) (δOrdinary K m z.2).2).measure_preimage
      (coset_open (A z.1)).measurableSet.nullMeasurableSet,finiteHaar_coset]
    exact ENNReal.one_lt_top
  · ext x
    obtain ⟨q,g,h⟩ := representative_cover x
    exact iff_of_true ⟨_,⟨(q,g),rfl⟩,h⟩ (mem_univ x)

def lift (G : Arch m K) : Infinite K m :=
  if h : Regular G then fun v => GeneralLinearGroup.mk'' (Matrix.of (G v)) (isUnit_iff_ne_zero.mpr (h v))
  else 1

theorem rows_lift {G : Arch m K} (h : Regular G) : rows (lift G) = G := by
  rw [lift,dite_eq_left h]
  rfl

theorem lift_rows (x : Infinite K m) : lift (rows x) = x := by
  funext v
  apply Units.ext
  rw [lift,dite_eq_left (rows_regular x)]
  rfl

theorem lift_measurable : Measurable (lift (K:=K) (m:=m)) := by
  rw [←measurable_rows_iff]
  have he : rows ∘ (lift (K:=K) (m:=m)) = fun x => if Regular x then x else rows 1 := by
    funext x
    by_cases hx : Regular x
    · rw [ite_eq_left hx,Function.comp_apply,rows_lift hx]
    · rw [ite_eq_right hx,Function.comp_apply,lift,dite_eq_right hx]
  rw [he]
  exact Measurable.ite regular_measurable measurable_id measurable_const

def archMeasure (K : Type) [Field K] [NumberField K] (m : ℕ) : Measure (Infinite K m) :=
  (archGauge K m).map lift

instance archMeasure_sfinite : SFinite (archMeasure K m) := by
  let (v : InfinitePlace K) : SigmaFinite (gauge m v.mult (mixedPlaceVolume v)) :=
    SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let : SigmaFinite (archGauge K m) := by unfold archGauge; infer_instance
  unfold archMeasure
  infer_instance

theorem rows_preserving (hm : 0 < m) : MeasurePreserving (rows (K:=K) (m:=m))
    (archMeasure K m) (archGauge K m) := by
  refine ⟨rows_measurable,?_⟩
  rw [archMeasure,Measure.map_map rows_measurable lift_measurable]
  have he : (rows ∘ lift) =ᵐ[archGauge K m] id := by
    filter_upwards [arch_regular m ⟨0,hm⟩] with G hG
    exact rows_lift (fun v => (hG v).1)
  rw [Measure.map_congr he,Measure.map_id]

theorem arch_preserving (hm : 0 < m) (g : GL (Fin m) K) :
    MeasurePreserving (fun x => x * (δOrdinary K m g).1) (archMeasure K m) (archMeasure K m) := by
  have hp : MeasurePreserving lift (archGauge K m) (archMeasure K m) := ⟨lift_measurable,rfl⟩
  have h := hp.comp ((right_preserving g).comp (rows_preserving hm))
  convert h using 1
  funext x
  simp only [Function.comp_apply,←rows_mul,lift_rows]

def measure (K : Type) [Field K] [NumberField K] (m : ℕ) : Measure (Ordinary K m) :=
  (archMeasure K m).prod (finiteHaar K m)

instance measure_sfinite : SFinite (measure K m) := by
  unfold measure
  infer_instance

theorem measure_preserving (hm : 0 < m) (g : GL (Fin m) K) :
    MeasurePreserving (fun x => x * δOrdinary K m g) (measure K m) (measure K m) :=
  (arch_preserving hm g).prod (measurePreserving_mul_right (finiteHaar K m) (δOrdinary K m g).2)

theorem strip_mass (hm : 0 < m) (a : ℝ) :
    measure K m (HigherWeilPair.strip (domain K m) logDet 1 a) =
      HigherWeilWindows.mass K m 1 :=
  strip_mass_of_product hm a _ _ (rows_preserving hm) finiteHaar_coset

end SelmerRank.HigherWeilOrdinary
