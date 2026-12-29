import SelmerRank.QuadricWeilMass
import SelmerRank.QuadricWeilCoords
import SelmerRank.WeilDisintegration
import SelmerRank.PfaffianWeilTorusMeasure

/-! The mixed measure on the level-four group is obtained by
disintegrating the two ordinary adelic measures along the split
determinant and the scalar torus. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.QuadricWeilMeasure
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilCoords QuadricWeilTopology
open PfaffianWeilAdeles (Torus Ordinary)
open PfaffianWeilTorus (cut cut_measurable cut_mass)
open CubicWeilUnfold (classMass_nonzero classMass_finite scalar localFactor)
open QuarticPoint (WeilPGL2Input)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

abbrev Ambient (K : Type) [Field K] [NumberField K] := Ordinary K 2 × Ordinary K 4

def ambient (K : Type) [Field K] [NumberField K] : Measure (Ambient K) :=
  (HigherWeilOrdinary.measure K 2).prod (HigherWeilOrdinary.measure K 4)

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

theorem translate_coords (s : QuadricWeilAdeles.Group K → Ker K) (a b u : Torus K) (z : QuadricWeilAdeles.Group K) (t : Torus K) :
    translate a b (coords s (u,z,t)) = coords s (a*u,z,b*t) := by
  rw [translate,coords,coords,← map_mul,← map_mul,mul_comm b t]
  simp only [WeilExtension.combine,map_mul,mul_assoc]

variable (s : QuadricWeilAdeles.Group K → Ker K) (hs : ∀ x, pG K (s x) = x) (he : MeasurableEmbedding (coords s))

def coordinateEquiv : Torus K × QuadricWeilAdeles.Group K × Torus K ≃ᵐ Ambient K where
  toEquiv := Equiv.ofBijective _ (coords_bijective s hs)
  measurable_toFun := he.measurable
  measurable_invFun := by
    apply he.measurable_comp_iff.mp
    let e := Equiv.ofBijective _ (coords_bijective s hs)
    change Measurable (e ∘ e.symm)
    rw [e.self_comp_symm]
    exact measurable_id

def mixed : Measure (QuadricWeilAdeles.Group K) :=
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

def normalized : Measure (QuadricWeilAdeles.Group K) :=
  (localFactor K 4 / scalar K ^ 18) • mixed s hs he


theorem normalized_four (hW : WeilPGL2Input K) {D : Set (QuadricWeilAdeles.Group K)}
    (hD : MeasurableSet D) (hd : WeilExtension.RightDomain (δGroup K) D) :
    normalized s hs he D = 4 := by
  have h := normalized_volume hW (mixed s hs he) s hs he (mixed_preserving s hs he) hD hd
  rw [normalized,Measure.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
  exact h

def measure (K : Type) [Field K] [NumberField K] : Measure (QuadricWeilAdeles.Group K) :=
  normalized sectionMap sectionMap_right embedding

theorem mass_four (hW : WeilPGL2Input K) {D : Set (QuadricWeilAdeles.Group K)}
    (hD : MeasurableSet D) (hd : WeilExtension.RightDomain (δGroup K) D) :
    measure K D = 4 := normalized_four sectionMap sectionMap_right embedding hW hD hd

theorem domain_four (hW : WeilPGL2Input K) :
    ∃ D : Set (QuadricWeilAdeles.Group K),
      MeasurableSet D ∧ WeilExtension.RightDomain (δGroup K) D ∧ measure K D = 4 := by
  obtain ⟨D,hD,hd⟩ := domain_exists K
  exact ⟨D,hD,hd,mass_four hW hD hd⟩

end SelmerRank.QuadricWeilMeasure
