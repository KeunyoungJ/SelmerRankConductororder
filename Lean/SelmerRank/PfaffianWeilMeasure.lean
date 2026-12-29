import SelmerRank.PfaffianWeilCharacter
import SelmerRank.HigherWeilTranslate
import SelmerRank.HigherWeilRecurrence
import SelmerRank.WeilDisintegration
import SelmerRank.PfaffianWeilTorusMeasure

/-! The adelic level-five measure obtained by disintegrating two ordinary
GL measures along the two scalar coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
set_option Elab.async false
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.PfaffianWeilMeasure
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilTransport
open PfaffianWeilTorus (cut cut_measurable cut_mass)
open CubicWeilUnfold (classMass_nonzero classMass_finite scalar scalar_nonzero scalar_finite)
open HigherWeilFinite (localProduct)
open QuarticPoint (WeilPGL2Input)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

abbrev Ambient (K : Type) [Field K] [NumberField K] := Ordinary K 5 × Ordinary K 5

def ambient (K : Type) [Field K] [NumberField K] : Measure (Ambient K) :=
  (HigherWeilOrdinary.measure K 5).prod (HigherWeilOrdinary.measure K 5)

instance ambient_sfinite : SFinite (ambient K) := by
  unfold ambient
  infer_instance

def translate (a b : Torus K) (y : Ambient K) : Ambient K :=
  asPair K (sT K a) * y * asPair K (iN K (iT K b))

theorem translate_preserving (a b : Torus K) :
    MeasurePreserving (translate a b) (ambient K) (ambient K) := by
  let l := asPair K (sT K a)
  let r := asPair K (iN K (iT K b))
  have hl : MeasurePreserving (fun y => l*y) (ambient K) (ambient K) :=
    (HigherWeilOrdinary.measure_left (by decide) l.1).prod
      (HigherWeilOrdinary.measure_left (by decide) l.2)
  have hr : MeasurePreserving (fun y => y*r) (ambient K) (ambient K) :=
    (HigherWeilOrdinary.measure_right (by decide) r.1).prod
      (HigherWeilOrdinary.measure_right (by decide) r.2)
  exact hr.comp hl

theorem translate_coords (s : PGroup K → Ker K) (a b u : Torus K) (z : PGroup K) (t : Torus K) :
    translate a b (coords s (u,z,t)) = coords s (a*u,z,b*t) := by
  rw [translate,coords,coords,← map_mul,← map_mul,mul_comm b t]
  simp only [WeilExtension.combine,map_mul,mul_assoc]

variable [MeasurableSpace (PGroup K)]
variable (s : PGroup K → Ker K) (hs : ∀ x, pG K (s x) = x) (he : MeasurableEmbedding (coords s))

def coordinateEquiv : Torus K × PGroup K × Torus K ≃ᵐ Ambient K where
  toEquiv := Equiv.ofBijective _ (coords_bijective s hs)
  measurable_toFun := he.measurable
  measurable_invFun := by
    apply he.measurable_comp_iff.mp
    let e := Equiv.ofBijective _ (coords_bijective s hs)
    change Measurable (e ∘ e.symm)
    rw [e.self_comp_symm]
    exact measurable_id

def mixed : Measure (PGroup K) :=
  WeilDisintegration.quotient (PfaffianWeilTorus.measure K) (ambient K)
    (coordinateEquiv s hs he) (cut K)

instance mixed_sfinite : SFinite (mixed s hs he) := by
  unfold mixed
  infer_instance

theorem mixed_preserving :
    MeasurePreserving (coords s)
      ((PfaffianWeilTorus.measure K).prod ((mixed s hs he).prod (PfaffianWeilTorus.measure K)))
      (ambient K) := by
  exact WeilDisintegration.pair_preserving (PfaffianWeilTorus.measure K) (ambient K)
    PfaffianWeilTorus.measure_right (coordinateEquiv s hs he) translate translate_preserving
    (translate_coords s) (cut K) cut_measurable (by rw [cut_mass]; exact classMass_nonzero)
    (by rw [cut_mass]; exact classMass_finite)

def normalized : Measure (PGroup K) :=
  ((ENNReal.ofReal (localProduct K 5))^2 / scalar K ^ 48) • mixed s hs he

/-- The normalized mass of every measurable right selector on the actual
level-five group, for any section giving measurable coordinates. -/
theorem normalized_five (hW : WeilPGL2Input K) {D : Set (PGroup K)}
    (hD : MeasurableSet D) (hd : WeilExtension.RightDomain (δGroup K) D) :
    normalized s hs he D = 5 := by
  have h := normalized_volume (HigherWeilOrdinary.measure K 5) (mixed s hs he) s hs he
    (mixed_preserving s hs he) (HigherWeilOrdinary.measure_preserving (by decide))
    HigherWeilOrdinary.domain_measurable hD (HigherWeilOrdinary.domain_exact K 5) hd
    (HigherWeilOrdinary.strip_mass (by decide)) (HigherWeilUnfold.rank_five hW)
  rw [normalized,Measure.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
  exact h

end SelmerRank.PfaffianWeilMeasure
