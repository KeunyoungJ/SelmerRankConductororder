import SelmerRank.QuarticArchWindowMass
import SelmerRank.QuarticArchHaarNormalization
import SelmerRank.QuarticUniformArch

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false
noncomputable section
open MeasureTheory Matrix Set Filter MulOpposite NumberField NumberField.InfinitePlace
open SelmerRank.QuarticPGLChart SelmerRank.QuarticPoint
open scoped Classical ENNReal MatrixGroups Topology NumberField BigOperators

namespace SelmerRank.QuarticArchChart
section
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    (e : F ≃+* E) (he : Isometry e)

def coords (n : ℕ) (x : Fin n→F) : Fin n→E := fun i=>e (x i)

theorem coords_bijective (n : ℕ) : Function.Bijective (coords e n) :=
  ⟨fun _ _ h=>funext (fun i=>e.injective (congrFun h i)),
   fun y=>⟨fun i=>e.symm (y i),funext (fun i=>e.apply_symm_apply (y i))⟩⟩

include he in
theorem coords_continuous (n : ℕ) : Continuous (coords e n) :=
  continuous_pi (fun i=>he.continuous.comp (continuous_apply i))

theorem coords_pair :
    coords e 2 ∘ pair=pair ∘ coords e 5 := by
  funext z i
  fin_cases i <;>
    simp [coords,pair,quarticNormalizedInvariantPair,BinaryQuartic.normalizedA,
      BinaryQuartic.normalizedB,BinaryQuartic.I,BinaryQuartic.J,BinaryQuartic.ofCoeffs,map_ofNat]

theorem coords_coeffs (f : BinaryQuartic F) :
    coords e 5 f.coeffs=(f.map e.toRingHom).coeffs := by
  funext i
  fin_cases i <;> rfl

theorem coords_window (x : Fin 3→F) :
    coords e 3 (quarticArchWindowStandardCoordinates x)=
      quarticArchWindowStandardCoordinates (coords e 3 x) := by
  funext i
  fin_cases i <;> simp [coords,quarticArchWindowStandardCoordinates]

include he in
theorem coords_box (x : Fin 3→F) :
    coords e 3 x∈quarticArchWindowBox E ↔ x∈quarticArchWindowBox F := by
  rw [quarticArchWindowBox_iff,quarticArchWindowBox_iff]
  simp only [coords,he.norm_map_of_map_zero (map_zero e)]

include he in
theorem coords_standard :
    (coords e 3) ⁻¹' quarticArchStandardWindow E=quarticArchStandardWindow F := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    obtain ⟨u,rfl⟩ := (coords_bijective e 3).2 y
    exact ⟨u,(coords_box e he u).mp hy,(coords_bijective e 3).1 ((coords_window e u).trans hxy)⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(coords_box e he u).mpr hu,(coords_window e u).symm⟩

theorem coords_window_matrix (x : Fin 3→F) :
    (quarticArchWindowMatrix x).map e.toRingHom=quarticArchWindowMatrix (coords e 3 x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticArchWindowMatrix,coords]

theorem coords_window_transform (x : Fin 3→F) (q : BinaryQuartic F)
    (H : Matrix (Fin 2) (Fin 2) F) :
    coords e 5 (((q.transform (quarticArchWindowMatrix x)).transform H).coeffs)=
      ((((q.map e.toRingHom).transform (quarticArchWindowMatrix (coords e 3 x))).transform
        (H.map e.toRingHom)).coeffs) := by
  rw [coords_coeffs,BinaryQuartic.map_transform,BinaryQuartic.map_transform,coords_window_matrix]

def graphRegion (B : Set (Fin 2→F)) (T : (Fin 2→F)→BinaryQuartic F→Prop)
    (H : Matrix (Fin 2) (Fin 2) F) : Set (Fin 5→F) :=
  {z | ∃ p∈B,∃ q,T p q ∧ ∃ x∈quarticArchWindowBox F,
    ((q.transform (quarticArchWindowMatrix x)).transform H).coeffs=z}

include he in
theorem coords_graph [CharZero E] (B : Set (Fin 2→E)) (q : (Fin 2→E)→BinaryQuartic E)
    (T : (Fin 2→F)→BinaryQuartic F→Prop) (H : Matrix (Fin 2) (Fin 2) F)
    (hT : ∀ p,coords e 2 p∈B→∀ f,T p f ↔ f.map e.toRingHom=q (coords e 2 p)) :
    graphRegion (coords e 2 ⁻¹' B) T H=
      coords e 5 ⁻¹' windowRegion q (H.map e.toRingHom) B := by
  ext z
  constructor
  · rintro ⟨p,hp,f,hf,x,hx,rfl⟩
    refine ⟨coords e 2 p,hp,_,⟨⟨_,(coords_box e he x).mpr hx⟩,rfl⟩,?_⟩
    rw [coords_window_transform,←(hT p hp f).mp hf,quarticArchWindowPoint,quarticProjective_smul_mk]
    rfl
  · rintro ⟨y,hy,_,⟨u,rfl⟩,hz⟩
    obtain ⟨p,rfl⟩ := (coords_bijective e 2).2 y
    obtain ⟨x,hx⟩ := (coords_bijective e 3).2 u.val
    obtain ⟨w,hw⟩ := (coords_bijective e 5).2 (q (coords e 2 p)).coeffs
    let f := BinaryQuartic.ofCoeffs w
    have hf : f.map e.toRingHom=q (coords e 2 p) := by
      have h := coords_coeffs e f
      rw [show f=BinaryQuartic.ofCoeffs w from rfl,BinaryQuartic.coeffs_ofCoeffs,hw] at h
      simpa only [BinaryQuartic.ofCoeffs_coeffs] using congrArg BinaryQuartic.ofCoeffs h.symm
    refine ⟨p,hy,f,(hT p hy f).mpr hf,x,(coords_box e he x).mp (hx.symm ▸ u.property),?_⟩
    apply (coords_bijective e 5).1
    rw [coords_window_transform,hf,hx]
    rw [quarticArchWindowPoint,quarticProjective_smul_mk] at hz
    exact hz

variable [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (μ : Measure F) [μ.IsAddHaarMeasure]

omit [ProperSpace F] [ProperSpace E] in
include he in
theorem coords_haar : (μ.map e).IsAddHaarMeasure := by
  have hi : Isometry e.symm := by
    intro a b
    rw [←he.edist_eq,e.apply_symm_apply,e.apply_symm_apply]
  exact e.toAddEquiv.isAddHaarMeasure_map μ he.continuous hi.continuous

omit [ProperSpace F] in
include he in
theorem coords_vector (n : ℕ) : (vector μ n).map (coords e n)=vector (μ.map e) n := by
  let : (μ.map e).IsAddHaarMeasure := coords_haar e he μ
  exact Measure.pi_map_pi (μ:=fun _ : Fin n=>μ) (f:=fun _=>e) (fun _=>he.continuous.measurable.aemeasurable)

include he in
theorem coords_factor (d : ℕ) : factor (μ.map e) d=factor μ d := by
  have hm := (coords_continuous e he 3).measurable
  have hρ : density d ∘ coords e 3=density d := by
    funext x
    have hv : den (coords e 3 x)=e (den x) := by simp [den,coords]
    simp only [Function.comp_apply,density,hv,he.norm_map_of_map_zero (map_zero e)]
  have hw : (weight μ d).map (coords e 3)=weight (μ.map e) d := by
    have h := density_map (vector μ 3) (coords e 3) hm (density d) (density_measurable d)
    rw [coords_vector e he μ 3,hρ] at h
    exact h.symm
  rw [factor,factor,←hw,Measure.map_apply hm quarticArchStandardWindow_compact.isClosed.measurableSet,
    coords_standard e he]

include he in
theorem coords_pushforward (d : ℕ) {R : Set (Fin 5→E)} {B : Set (Fin 2→E)}
    (hR : MeasurableSet R) (hB : MeasurableSet B)
    (h : Measure.map pair ((vector (μ.map e) 5).restrict R)=
      factor (μ.map e) d • (vector (μ.map e) 2).restrict B) :
    Measure.map pair ((vector μ 5).restrict (coords e 5 ⁻¹' R))=
      factor μ d • (vector μ 2).restrict (coords e 2 ⁻¹' B) := by
  have h2 := (coords_continuous e he 2).measurable
  have h5 := (coords_continuous e he 5).measurable
  apply ((coords_continuous e he 2).measurableEmbedding (coords_bijective e 2).1).map_injective
  rw [Measure.map_map h2 pair_continuous.measurable,coords_pair,
    ←Measure.map_map pair_continuous.measurable h5,←Measure.restrict_map h5 hR,
    coords_vector e he μ 5,h,Measure.map_smul _ h2.aemeasurable,←Measure.restrict_map h2 hB,
    coords_vector e he μ 2,coords_factor e he]

include he in
theorem graph_pushforward [CharZero E] (d : ℕ) (B : Set (Fin 2→E)) (q : (Fin 2→E)→BinaryQuartic E)
    (T : (Fin 2→F)→BinaryQuartic F→Prop) (H : Matrix (Fin 2) (Fin 2) F)
    (hB : MeasurableSet B)
    (hT : ∀ p,coords e 2 p∈B→∀ f,T p f ↔ f.map e.toRingHom=q (coords e 2 p))
    (h : MeasurableSet (windowRegion q (H.map e.toRingHom) B) ∧
      Measure.map pair ((vector (μ.map e) 5).restrict (windowRegion q (H.map e.toRingHom) B))=
        factor (μ.map e) d • (vector (μ.map e) 2).restrict B) :
    MeasurableSet (graphRegion (coords e 2 ⁻¹' B) T H) ∧
      Measure.map pair ((vector μ 5).restrict (graphRegion (coords e 2 ⁻¹' B) T H))=
        factor μ d • (vector μ 2).restrict (coords e 2 ⁻¹' B) := by
  rw [coords_graph e he B q T H hT]
  exact ⟨h.1.preimage (coords_continuous e he 5).measurable,coords_pushforward e he μ d h.1 hB h.2⟩

end

end SelmerRank.QuarticArchChart
