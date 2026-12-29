import SelmerRank.QuadricWeilAdeles
import SelmerRank.PfaffianWeilCharacter
import SelmerRank.HigherWeilTranslate
import SelmerRank.HigherWeilRecurrence

/-! Comparison of level-four determinant strips and normalization by
the product of special-linear Euler factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5400
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.QuadricWeilAdeles
open QuadricWeilGroup
open PfaffianWeilAdeles (Torus Ordinary δTorus δOrdinary)
open PfaffianWeilTorus (logTorus logTorus_mul logTorus_δ)
open PfaffianWeilTransport (logTorus_pow)
open HigherWeilOrdinary (logDet)
variable {K : Type} [Field K] [NumberField K]

theorem detsecond_coord {F : Type} [Field F] (u : Fˣ) (h : Kernel F) (t : Fˣ) :
    detSecond (split u * (h * central t).val) = detSecond h.val * t^4 := by
  rw [map_mul,split_detSecond,one_mul,Subgroup.coe_mul,map_mul,central_detSecond]

private theorem pow_fst (z : Torus K) (m : ℕ) : (z^m).1 = z.1^m := rfl
private theorem pow_snd (z : Torus K) (m : ℕ) : (z^m).2 = z.2^m := rfl

theorem det_coords (s : Group K → Ker K) (u : Torus K) (z : Group K) (t : Torus K) :
    HigherWeilOrdinary.det K 4 (coords s (u,z,t)).2 =
      HigherWeilOrdinary.det K 4 (asPair K (iN K (s z))).2 * t^4 := by
  apply Prod.ext
  · funext v
    rw [Prod.fst_mul,pow_fst,Pi.mul_apply,Pi.pow_apply]
    exact detsecond_coord (u.1 v) ((s z).1 v) (t.1 v)
  · apply RestrictedProduct.ext
    intro v
    rw [Prod.snd_mul,pow_snd,RestrictedProduct.mul_apply,RestrictedProduct.pow_apply]
    exact detsecond_coord (u.2 v) ((s z).2 v) (t.2 v)

theorem pair_det (g : QuadricWeilAdeles.Pair K) :
    HigherWeilOrdinary.det K 2 (asPair K g).1 ^ 1 *
      HigherWeilOrdinary.det K 4 (asPair K g).2 = pT K g := by
  apply Prod.ext
  · funext v
    rw [Prod.fst_mul,pow_fst,Pi.mul_apply,Pi.pow_apply]
    rfl
  · apply RestrictedProduct.ext
    intro v
    rw [Prod.snd_mul,pow_snd,RestrictedProduct.mul_apply,RestrictedProduct.pow_apply]
    rfl

theorem character_coords (s : Group K → Ker K) (u : Torus K) (z : Group K) (t : Torus K) :
    HigherWeilOrdinary.det K 2 (coords s (u,z,t)).1 ^ 1 *
      HigherWeilOrdinary.det K 4 (coords s (u,z,t)).2 = u := by
  rw [coords,pair_det]
  exact WeilExtension.combine_proj (iN K) (pT K) (exact_det K) (sT K) (pT_sT K) _

def base (s : Group K → Ker K) (z : Group K) :=
  logDet (asPair K (iN K (s z))).2

theorem logDet_second (s : Group K → Ker K) (u : Torus K) (z : Group K) (t : Torus K) :
    logDet (coords s (u,z,t)).2 = base s z + (4:ℕ) * logTorus t := by
  rw [logDet,det_coords,logTorus_mul,logTorus_pow]
  rfl

theorem logDet_character (s : Group K → Ker K) (u : Torus K) (z : Group K) (t : Torus K) :
    (1:ℕ) * logDet (coords s (u,z,t)).2 + logDet (coords s (u,z,t)).1 = logTorus u := by
  have h := congrArg logTorus (character_coords s u z t)
  rw [pow_one,logTorus_mul,add_comm] at h
  rw [Nat.cast_one,one_mul]
  exact h

section Mass

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
open HigherWeilOrdinary (logDet_measurable logDet_right)
open PfaffianWeilTorus (measure domain logTorus_measurable domain_measurable domain_exact strip_mass)
open WeilExtension (RightDomain)
open CubicWeilUnfold (classMass scalar)
open HigherWeilPair (strip)

variable [MeasurableSpace (Group K)]

theorem base_measurable (s : Group K → Ker K) (h : Measurable (coords s)) :
    Measurable (base s) := by
  have he : base s = fun z => logDet (coords s (1,z,1)).2 := by
    funext z
    rw [logDet_second]
    have hz : logTorus (1:Torus K) = 0 := by simpa using logTorus_δ (1:Kˣ)
    rw [hz,mul_zero,add_zero]
  rw [he]
  exact logDet_measurable.comp (measurable_snd.comp
    (h.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))))


theorem mass_identity (ν : Measure (Group K)) [SFinite ν]
    (s : Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s))
    (hp : MeasurePreserving (coords s) ((measure K).prod (ν.prod (measure K)))
      ((HigherWeilOrdinary.measure K 2).prod (HigherWeilOrdinary.measure K 4)))
    {V : Set (Group K)} (hV : MeasurableSet V) (heV : RightDomain (δGroup K) V) :
    HigherWeilWindows.mass K 4 1 * HigherWeilWindows.mass K 2 1 =
      classMass K ^ 2 / 4 * ν V := by
  let : Countable (GL (Fin 4) K) := CubicWeilUnfold.countable_GL K 4
  let : Countable (GL (Fin 2) K) := CubicWeilUnfold.countable_GL K 2
  have hφ : MeasurableEmbedding (Prod.swap ∘ coords s) :=
    MeasurableEquiv.prodComm.measurableEmbedding.comp he
  exact HigherWeilPair.product_mass
    (HigherWeilOrdinary.measure K 4) (HigherWeilOrdinary.measure K 2) (measure K) ν 4 1 (by decide)
    HigherWeilOrdinary.domain_measurable HigherWeilOrdinary.domain_measurable domain_measurable hV
    logDet_measurable logDet_measurable logTorus_measurable (base_measurable s he.measurable)
    (HigherWeilOrdinary.domain_exact K 4) (HigherWeilOrdinary.domain_exact K 2)
    logDet_right logDet_right (HigherWeilOrdinary.measure_preserving (by decide))
    (HigherWeilOrdinary.measure_preserving (by decide))
    (HigherWeilOrdinary.strip_mass (by decide) 0) (HigherWeilOrdinary.strip_mass (by decide))
    strip_mass (Prod.swap ∘ coords s) hφ.injective (Measure.measurePreserving_swap.comp hp)
    (hφ.measurableSet_image' (domain_measurable.prod (hV.prod domain_measurable)))
    (coords_swap_selector s hs (domain_exact K) heV) (logDet_second s) (logDet_character s)


open HigherWeilFinite (localProduct)
open CubicWeilUnfold (localFactor classMass classMass_finite classMass_nonzero scalar scalar_finite scalar_nonzero)
open HigherWeilWindows (mass)
open QuarticPoint (WeilPGL2Input)

omit [MeasurableSpace (Group K)] in
theorem factor_four :
    localFactor K 4 = ENNReal.ofReal (localProduct K 4) * ENNReal.ofReal (localProduct K 2) := by
  obtain ⟨h,p⟩ := HigherWeilFinite.product (K:=K) (n:=2) (by decide)
  obtain ⟨g,q⟩ := HigherWeilFinite.product (K:=K) (n:=4) (by decide)
  have h₄ : (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 4) =
      localProduct K 2 * localProduct K 4 := (h.mul g).tprod_eq
  rw [localFactor,h₄,mul_comm,ENNReal.ofReal_mul q.le]

omit [MeasurableSpace (Group K)] in
theorem value_of_mass (hW : WeilPGL2Input K) (M : ℝ≥0∞)
    (hM : mass K 4 1 * mass K 2 1 = classMass K ^ 2 / 4 * M) :
    localFactor K 4 * M / scalar K ^ 18 = 4 := by
  have h₂ : ENNReal.ofReal (localProduct K 2) * mass K 2 1 = classMass K * scalar K ^ 3 :=
    HigherWeilWindows.mass_two hW
  have h : localFactor K 4 * (mass K 4 1 * mass K 2 1) =
      classMass K ^ 2 * scalar K ^ 18 := by
    rw [factor_four,mul_mul_mul_comm,HigherWeilUnfold.rank_four hW,h₂,mul_mul_mul_comm,←pow_add,
      pow_two]
  have he : classMass K ^ 2 * (localFactor K 4 * M / 4) = classMass K ^ 2 * scalar K ^ 18 := by
    rw [←h,hM]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hh := (ENNReal.mul_right_inj (pow_ne_zero 2 classMass_nonzero)
    (ENNReal.pow_ne_top classMass_finite)).mp he
  have he' := (ENNReal.eq_div_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by finiteness)).mp hh.symm
  rw [eq_comm,ENNReal.eq_div_iff (pow_ne_zero 18 scalar_nonzero)
    (ENNReal.pow_ne_top scalar_finite),mul_comm]
  exact he'


theorem normalized_volume (hW : WeilPGL2Input K)
    (ν : Measure (Group K)) [SFinite ν]
    (s : Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s))
    (hp : MeasurePreserving (coords s) ((measure K).prod (ν.prod (measure K)))
      ((HigherWeilOrdinary.measure K 2).prod (HigherWeilOrdinary.measure K 4)))
    {V : Set (Group K)} (hV : MeasurableSet V) (heV : RightDomain (δGroup K) V) :
    localFactor K 4 * ν V / scalar K ^ 18 = 4 :=
  value_of_mass hW _ (mass_identity ν s hs he hp hV heV)

end Mass
end SelmerRank.QuadricWeilAdeles
