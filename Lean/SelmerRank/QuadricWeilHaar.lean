import SelmerRank.QuadricWeilMeasure
import SelmerRank.WeilGroupCovolume
import SelmerRank.WeilHaarDescent

/-! Independence of scalar section, bi-invariance and inversion on the
level-four adelic group. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4000
set_option Elab.async false
noncomputable section
open Matrix NumberField Set MeasureTheory
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.QuadricWeilMeasure
open QuadricWeilGroup QuadricWeilAdeles QuadricWeilCoords QuadricWeilTopology
open PfaffianWeilAdeles (Torus)
open PfaffianWeilTorus (cut cut_measurable cut_mass)
open CubicWeilUnfold (classMass_nonzero classMass_finite)
open QuarticPoint (WeilPGL2Input)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

def mixedMeasure (K : Type) [Field K] [NumberField K] : Measure (QuadricWeilAdeles.Group K) :=
  mixed sectionMap sectionMap_right embedding

theorem measure_eq : measure K =
    (CubicWeilUnfold.localFactor K 4 / CubicWeilUnfold.scalar K ^ 18) • mixedMeasure K := rfl

instance mixedMeasure_sfinite : SFinite (mixedMeasure K) := by
  unfold mixedMeasure
  infer_instance

instance measure_sfinite : SFinite (measure K) := by
  rw [measure_eq]
  infer_instance

theorem central_commute {F : Type} [Field F] (t : Fˣ) (n : Kernel F) :
    central t * n = n * central t := by
  have h : central t ∈ Subgroup.center (Kernel F) :=
    matrixCentralTorus_le_center 2 4 1 (-2) 1 (by decide) ⟨t,rfl⟩
  exact (Subgroup.mem_center_iff.mp h n).symm

theorem iT_commute (n : Ker K) (t : Torus K) : iT K t * n = n * iT K t :=
  Prod.ext (funext fun v => central_commute (t.1 v) (n.1 v))
    (RestrictedProduct.ext _ _ fun v => central_commute (t.2 v) (n.2 v))

def includeKer (K : Type) [Field K] [NumberField K] : Ker K →* Ambient K :=
  (asPair K).toMonoidHom.comp (iN K)

theorem coord_formula (s : QuadricWeilAdeles.Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s)) (a : Torus K) (x : QuadricWeilAdeles.Group K) (b : Torus K) :
    coordinateEquiv s hs he (a,x,b) = asPair K (sT K a) * includeKer K (s x * iT K b) :=
  map_mul (asPair K) _ _

theorem mixed_transport (s : QuadricWeilAdeles.Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s)) (n : Ker K) :
    MeasurePreserving (fun x => x*pG K n) (mixedMeasure K) (mixed s hs he) := by
  have hr : MeasurePreserving (fun y => y * includeKer K n) (ambient K) (ambient K) :=
    (HigherWeilOrdinary.measure_right (by decide) (includeKer K n).1).prod
      (HigherWeilOrdinary.measure_right (by decide) (includeKer K n).2)
  exact WeilHaarDescent.right (B:=cut K) PfaffianWeilTorus.measure_right cut_measurable
    (by rw [cut_mass]; exact classMass_nonzero) (by rw [cut_mass]; exact classMass_finite)
    (coordinateEquiv sectionMap sectionMap_right embedding) (coordinateEquiv s hs he)
    (mixed_preserving sectionMap sectionMap_right embedding) (mixed_preserving s hs he) (pG K) (iT K) (includeKer K)
    (fun a => asPair K (sT K a)) (exact_center K) iT_commute sectionMap s sectionMap_right hs
    (coord_formula sectionMap sectionMap_right embedding) (coord_formula s hs he) n hr

theorem mixed_independent (s : QuadricWeilAdeles.Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s)) : mixed s hs he = mixedMeasure K := by
  simpa only [map_one,mul_one,Measure.map_id'] using (mixed_transport s hs he 1).map_eq.symm

theorem normalized_independent (s : QuadricWeilAdeles.Group K → Ker K) (hs : ∀ x, pG K (s x) = x)
    (he : MeasurableEmbedding (coords s)) : normalized s hs he = measure K := by
  rw [normalized,mixed_independent,measure_eq]

theorem mixedMeasure_right (a : QuadricWeilAdeles.Group K) :
    MeasurePreserving (fun x => x*a) (mixedMeasure K) (mixedMeasure K) := by
  have h := mixed_transport sectionMap sectionMap_right embedding (sectionMap a)
  rw [sectionMap_right] at h
  exact h

theorem measure_right (a : QuadricWeilAdeles.Group K) :
    MeasurePreserving (fun x => x*a) (measure K) (measure K) := by
  rw [measure_eq]
  exact (mixedMeasure_right a).smul_measure _

theorem measure_inv (hW : WeilPGL2Input K) :
    MeasurePreserving (fun x : QuadricWeilAdeles.Group K => x⁻¹) (measure K) (measure K) := by
  let := group_borel_global (K:=K)
  obtain ⟨D,hD,hd,h⟩ := domain_four hW
  exact WeilHaarDescent.inversion measure_right hD hd
    (by rw [h]; norm_num) (by rw [h]; finiteness)
    (fun D hD hd => (mass_four hW hD hd).trans h.symm)

theorem measure_left (hW : WeilPGL2Input K) (a : QuadricWeilAdeles.Group K) :
    MeasurePreserving (fun x => a*x) (measure K) (measure K) :=
  WeilHaarDescent.left (measure_inv hW) measure_right a

theorem measure_four_left (hW : WeilPGL2Input K) {D : Set (QuadricWeilAdeles.Group K)} (hD : MeasurableSet D)
    (hd : ∀ x : QuadricWeilAdeles.Group K, ∃! g, δGroup K g * x ∈ D) : measure K D = 4 := by
  have hi := measure_inv hW
  rw [← hi.measure_preimage hD.nullMeasurableSet]
  refine mass_four hW (hi.measurable hD) ?_
  intro x
  obtain ⟨g,hg,hu⟩ := hd x⁻¹
  refine ⟨g⁻¹,?_,?_⟩
  · simpa only [mem_preimage,_root_.mul_inv_rev,map_inv,inv_inv] using hg
  · intro a ha
    have he : a⁻¹ = g := hu a⁻¹ (by simpa only [mem_preimage,_root_.mul_inv_rev,map_inv] using ha)
    rw [← he,inv_inv]

set_option synthInstance.maxHeartbeats 150000 in
theorem haar_and_covolume (hW : WeilPGL2Input K) :
    (measure K).IsHaarMeasure ∧
      MeasureTheory.covolume (δGroup K).range (QuadricWeilAdeles.Group K) (measure K) = 4 := by
  let := group_borel_global (K:=K)
  obtain ⟨hi,hd⟩ := QuadricWeilTopology.diagonal (K:=K)
  let := hd
  exact WeilGroupCovolume.haar_and_covolume (δGroup K) (measure K)
    hi (measure_left hW) (by norm_num) (by finiteness) (measure_four_left hW)

end SelmerRank.QuadricWeilMeasure
