import SelmerRank.HigherWeilPair
import SelmerRank.PfaffianWeilTorus

/-! Simultaneous representatives for finite and infinite coordinates
of the adelic general linear group. -/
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

instance ordinaryFMeasurable (K : Type) [Field K] [NumberField K] (m : ℕ) :
    MeasurableSpace (OrdinaryF K m) := borel _

instance ordinaryFBorel (K : Type) [Field K] [NumberField K] (m : ℕ) :
    BorelSpace (OrdinaryF K m) := ⟨rfl⟩

def base (I : Ideals m K) : OrdinaryF K m :=
  RestrictedProduct.mk (fun v => (diag (canonical I v))⁻¹) (by
    filter_upwards [(canonical_frame I).finite] with v hv
    have he : diag (canonical I v) = 1 := by rw [hv]; exact CubicWeilFinite.diag_one
    rw [he,inv_one]
    exact (ordinary v m).one_mem)

def coset (I : Ideals m K) : Set (OrdinaryF K m) :=
  {x | x * (base I)⁻¹ ∈ ordinaryU K m}

theorem coset_open (I : Ideals m K) : IsOpen (coset I) :=
  (ordinaryU_open K m).preimage (continuous_id.mul_const _)

theorem coset_mem (I : Ideals m K) (x : OrdinaryF K m) :
    x ∈ coset I ↔ ∀ v, x v * diag (canonical I v) ∈ ordinary v m := by
  change (∀ v, x v * ((diag (canonical I v))⁻¹)⁻¹ ∈ ordinary v m) ↔ _
  simp only [inv_inv]

theorem coset_arrow {I J : Ideals m K} {x : OrdinaryF K m} (hx : x ∈ coset I)
    (g : GL (Fin m) K) : x * (δOrdinary K m g).2 ∈ coset J ↔ Arrow I J g := by
  rw [coset_mem,arrow_iff_relative (canonical_frame I) (canonical_frame J)]
  refine forall_congr' fun v => ?_
  rw [←mem_ordinary]
  change x v * GeneralLinearGroup.map (algebraMap K (LocalField v)) g * diag (canonical J v) ∈
    ordinary v m ↔ _ ∈ ordinary v m
  have h := (coset_mem I x).mp hx v
  rw [←(ordinary v m).mul_mem_cancel_left (y:=relative (canonical I) (canonical J) g v) h,relative]
  simp only [mul_assoc,mul_inv_cancel_left]

abbrev Infinite (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  ∀ v : InfinitePlace K, GL (Fin m) v.Completion

def rows (G : Infinite K m) : Arch m K := fun v i j => (G v).val i j

theorem rows_regular (G : Infinite K m) : Regular (rows G) := fun v => (G v).det_ne_zero

theorem rows_mul (G : Infinite K m) (g : GL (Fin m) K) :
    rows (G * (δOrdinary K m g).1) = right g (rows G) := rfl


instance infiniteMeasurable (K : Type) [Field K] [NumberField K] (m : ℕ) :
    MeasurableSpace (Infinite K m) := MeasurableSpace.comap rows inferInstance

theorem rows_measurable : Measurable (rows (K:=K) (m:=m)) := Measurable.of_comap_le le_rfl

theorem measurable_rows_iff {X : Type} [MeasurableSpace X] {f : X → Infinite K m} :
    Measurable (rows ∘ f) ↔ Measurable f := by
  rw [measurable_iff_comap_le,measurable_iff_comap_le,←MeasurableSpace.comap_comp]
  rfl

def detF (K : Type) [Field K] [NumberField K] (m : ℕ) : OrdinaryF K m →* TorusF K :=
  WeilRestricted.map _ _ (fun _ => GeneralLinearGroup.det)
    (fun v g hg => ((mem_ordinary v g).mp hg).2)

def det (K : Type) [Field K] [NumberField K] (m : ℕ) : Ordinary K m →* Torus K :=
  (MonoidHom.pi fun v : InfinitePlace K => (GeneralLinearGroup.det (n:=Fin m)
    (R:=v.Completion)).comp (Pi.evalMonoidHom _ v)).prodMap (detF K m)

@[simp] theorem det_arch (x : Ordinary K m) (v : InfinitePlace K) :
    (det K m x).1 v = GeneralLinearGroup.det (x.1 v) := rfl

@[simp] theorem det_fin (x : Ordinary K m) (v : FinitePrime K) :
    (det K m x).2 v = GeneralLinearGroup.det (x.2 v) := rfl

theorem det_δ (g : GL (Fin m) K) :
    det K m (δOrdinary K m g) = δTorus K (GeneralLinearGroup.det g) := by
  refine Prod.ext (funext fun v => Units.ext ?_) (RestrictedProduct.ext _ _ fun v => Units.ext ?_)
  · exact ((algebraMap K v.Completion).map_det g.val).symm
  · exact ((algebraMap K (LocalField v)).map_det g.val).symm

def logDet (x : Ordinary K m) := logTorus (det K m x)

theorem logDet_mul (x y : Ordinary K m) : logDet (x*y) = logDet x + logDet y := by
  rw [logDet,map_mul,logTorus_mul]
  rfl

theorem logDet_δ (g : GL (Fin m) K) : logDet (δOrdinary K m g) = 0 := by
  rw [logDet,det_δ,logTorus_δ]

theorem logDet_right (g : GL (Fin m) K) (x : Ordinary K m) :
    logDet (x * δOrdinary K m g) = logDet x := by
  rw [logDet_mul,logDet_δ,add_zero]

theorem ideal_detF_locallyConstant :
    IsLocallyConstant (fun x => ideal (detF K m x)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro I
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have he : ideal (detF K m x) = I := hx
  have hu : (fun y => x⁻¹ * y) ⁻¹' (ordinaryU K m : Set (OrdinaryF K m)) ∈ 𝓝 x :=
    ((ordinaryU_open K m).preimage (continuous_const.mul continuous_id)).mem_nhds
      (show x⁻¹ * x ∈ ordinaryU K m by rw [inv_mul_cancel]; exact (ordinaryU K m).one_mem)
  refine Filter.mem_of_superset hu fun y h => ?_
  have hi : ideal (detF K m (x⁻¹*y)) = 1 := (ideal_one _).mpr
    (fun v => ((mem_ordinary v _).mp (h v)).2)
  change ideal (detF K m y) = I
  calc
    _ = ideal (detF K m (x*(x⁻¹*y))) := by rw [mul_inv_cancel_left]
    _ = I := by rw [map_mul,ideal_mul,hi,mul_one,he]

theorem logDet_eq (x : Ordinary K m) :
    logDet x = Real.log (modulus (rows x.1)) + Real.log (CubicWeilFinite.norm (ideal (detF K m x.2))) := by
  have h := rows_regular x.1
  rw [logDet,logTorus,modulus,
    Real.log_prod (fun v _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (h v)))]
  simp only [Real.log_pow,CubicWeilUnit.logNorm,CubicWeilUnit.localLog]
  rfl

theorem logDet_measurable : Measurable (logDet (K:=K) (m:=m)) := by
  have hc : Continuous (fun x => Real.log (CubicWeilFinite.norm (ideal (detF K m x)))) :=
    (ideal_detF_locallyConstant.comp (fun I => Real.log (CubicWeilFinite.norm I))).continuous
  simp_rw [show logDet (K:=K) (m:=m) = _ from funext (logDet_eq (K:=K) (m:=m))]
  exact (modulus_measurable.comp (rows_measurable.comp measurable_fst)).log.add
    (hc.measurable.comp measurable_snd)

end SelmerRank.HigherWeilOrdinary
