import SelmerRank.PfaffianWeilTransport
import SelmerRank.HigherWeilOrdinary
import SelmerRank.PfaffianWeilTorusDomain
import SelmerRank.PfaffianWeilSlices

/-! Genuine idelic determinant identities on both adelic factors. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
set_option Elab.async false
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.PfaffianWeilTransport
open PfaffianWeilGroup PfaffianWeilAdeles
open PfaffianWeilTorus (logTorus logTorus_mul logTorus_δ)
open HigherWeilOrdinary (logDet)

variable {K : Type} [Field K] [NumberField K]

theorem logTorus_pow (u : Torus K) (m : ℕ) : logTorus (u^m) = m * logTorus u := by
  induction m with
  | zero => simpa using logTorus_δ (1:Kˣ)
  | succ n h => rw [pow_succ,logTorus_mul,h,Nat.cast_succ,add_mul,one_mul]

theorem detfirst_coord {F : Type} [Field F] (u : Fˣ) (h : Kernel F) (t : Fˣ) :
    detFirst (split u * (h * central t).val) = detFirst h.val * t^5 := by
  rw [map_mul,split_detFirst,one_mul,Subgroup.coe_mul,map_mul,central_detFirst]

private theorem pow_fst (z : Torus K) (m : ℕ) : (z^m).1 = z.1^m := rfl
private theorem pow_snd (z : Torus K) (m : ℕ) : (z^m).2 = z.2^m := rfl

theorem det_coords (s : PGroup K → Ker K) (u : Torus K) (z : PGroup K) (t : Torus K) :
    HigherWeilOrdinary.det K 5 (coords s (u,z,t)).1 =
      HigherWeilOrdinary.det K 5 (asPair K (iN K (s z))).1 * t^5 := by
  apply Prod.ext
  · funext v
    rw [Prod.fst_mul,pow_fst,Pi.mul_apply,Pi.pow_apply]
    exact detfirst_coord (u.1 v) ((s z).1 v) (t.1 v)
  · apply RestrictedProduct.ext
    intro v
    rw [Prod.snd_mul,pow_snd,RestrictedProduct.mul_apply,RestrictedProduct.pow_apply]
    exact detfirst_coord (u.2 v) ((s z).2 v) (t.2 v)

theorem pair_det (g : PfaffianWeilAdeles.Pair K) :
    HigherWeilOrdinary.det K 5 (asPair K g).1 ^ 2 *
      HigherWeilOrdinary.det K 5 (asPair K g).2 = pT K g := by
  apply Prod.ext
  · funext v
    rw [Prod.fst_mul,pow_fst,Pi.mul_apply,Pi.pow_apply]
    rfl
  · apply RestrictedProduct.ext
    intro v
    rw [Prod.snd_mul,pow_snd,RestrictedProduct.mul_apply,RestrictedProduct.pow_apply]
    rfl

theorem character_coords (s : PGroup K → Ker K) (u : Torus K) (z : PGroup K) (t : Torus K) :
    HigherWeilOrdinary.det K 5 (coords s (u,z,t)).1 ^ 2 *
      HigherWeilOrdinary.det K 5 (coords s (u,z,t)).2 = u := by
  rw [coords,pair_det]
  exact WeilExtension.combine_proj (iN K) (pT K) (exact_det K) (sT K) (pT_sT K) _

def base (s : PGroup K → Ker K) (z : PGroup K) :=
  logDet (asPair K (iN K (s z))).1

theorem logDet_first (s : PGroup K → Ker K) (u : Torus K) (z : PGroup K) (t : Torus K) :
    logDet (coords s (u,z,t)).1 = base s z + (5:ℕ) * logTorus t := by
  rw [logDet,det_coords,logTorus_mul,logTorus_pow]
  rfl

theorem logDet_character (s : PGroup K → Ker K) (u : Torus K) (z : PGroup K) (t : Torus K) :
    (2:ℕ) * logDet (coords s (u,z,t)).1 + logDet (coords s (u,z,t)).2 = logTorus u := by
  have h := congrArg logTorus (character_coords s u z t)
  rw [logTorus_mul,logTorus_pow] at h
  exact h

section Mass

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel
open HigherWeilOrdinary (logDet_measurable logDet_right)
open PfaffianWeilTorus (measure domain logTorus_measurable domain_measurable domain_exact strip_mass)
open WeilExtension (RightDomain)
open CubicWeilUnfold (classMass scalar)
open HigherWeilPair (strip)

variable [MeasurableSpace (PGroup K)]

theorem base_measurable (s : PGroup K → Ker K) (h : Measurable (coords s)) :
    Measurable (base s) := by
  have he : base s = fun z => logDet (coords s (1,z,1)).1 := by
    funext z
    rw [logDet_first]
    have hz : logTorus (1:Torus K) = 0 := by simpa using logTorus_δ (1:Kˣ)
    rw [hz,mul_zero,add_zero]
  rw [he]
  exact logDet_measurable.comp (measurable_fst.comp
    (h.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))))

/-- The selector comparison on the actual adelic groups. The remaining
measure hypothesis is disintegration on the whole group, before any
quotient is taken. -/
theorem mass_identity (μ : Measure (Ordinary K 5)) [SFinite μ]
    (ν : Measure (PGroup K)) [SFinite ν]
    (s : PGroup K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s))
    (hp : MeasurePreserving (coords s) ((measure K).prod (ν.prod (measure K))) (μ.prod μ))
    (hr : ∀ g, MeasurePreserving (fun x => x * δOrdinary K 5 g) μ μ)
    {D : Set (Ordinary K 5)} {V : Set (PGroup K)}
    (hD : MeasurableSet D) (hV : MeasurableSet V)
    (heD : RightDomain (δOrdinary K 5) D) (heV : RightDomain (δGroup K) V)
    {Z : ℝ≥0∞} (hZ : ∀ a, μ (strip D logDet 1 a) = Z) :
    Z^2 = classMass K ^ 2 / 5 * ν V := by
  let : Countable (GL (Fin 5) K) := CubicWeilUnfold.countable_GL K 5
  rw [pow_two]
  exact HigherWeilPair.product_mass μ μ (measure K) ν 5 2 (by decide)
    hD hD domain_measurable hV logDet_measurable logDet_measurable logTorus_measurable
    (base_measurable s he.measurable) heD heD logDet_right logDet_right hr hr (hZ 0) hZ
    strip_mass (coords s) he.injective hp
    (he.measurableSet_image' (domain_measurable.prod (hV.prod domain_measurable)))
    (coords_selector s hs (domain_exact K) heV) (logDet_first s) (logDet_character s)

theorem normalized_volume (μ : Measure (Ordinary K 5)) [SFinite μ]
    (ν : Measure (PGroup K)) [SFinite ν]
    (s : PGroup K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s))
    (hp : MeasurePreserving (coords s) ((measure K).prod (ν.prod (measure K))) (μ.prod μ))
    (hr : ∀ g, MeasurePreserving (fun x => x * δOrdinary K 5 g) μ μ)
    {D : Set (Ordinary K 5)} {V : Set (PGroup K)}
    (hD : MeasurableSet D) (hV : MeasurableSet V)
    (heD : RightDomain (δOrdinary K 5) D) (heV : RightDomain (δGroup K) V)
    {P Z : ℝ≥0∞} (hZ : ∀ a, μ (strip D logDet 1 a) = Z)
    (hP : P * Z = classMass K * scalar K ^ 24) :
    P^2 * ν V / scalar K ^ 48 = 5 :=
  PfaffianWeilSlices.value_of_strips P Z (ν V) hP
    (mass_identity μ ν s hs he hp hr hD hV heD heV hZ)

end Mass

end SelmerRank.PfaffianWeilTransport
