import SelmerRank.QuarticArchSmallWindow
import SelmerRank.ArchDefinability
import SelmerRank.QuarticLocalSmooth

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option Elab.async false
noncomputable section
open Matrix NumberField NumberField.InfinitePlace
open scoped Classical NumberField

namespace SelmerRank
section Definability
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem RealExpComplex.sub {f g : E→ℂ} (hf : RealExpComplex E f) (hg : RealExpComplex E g) :
    RealExpComplex E (fun z=>f z-g z) :=
  ⟨by simpa only [Complex.sub_re] using hf.1.sub hg.1,by simpa only [Complex.sub_im] using hf.2.sub hg.2⟩

theorem RealExpComplex.eq {f g : E→ℂ} (hf : RealExpComplex E f) (hg : RealExpComplex E g) :
    RealExpRegion E (fun z=>f z=g z) := by
  simp_rw [Complex.ext_iff]
  exact (RealExpRegion.eq hf.1 hg.1).and (RealExpRegion.eq hf.2 hg.2)

theorem quarticArchWindowEquation_definable (r f : E→Fin 5→ℂ) (x : E→Fin 3→ℂ)
    (hr : ∀ i,RealExpComplex E (fun z=>r z i)) (hf : ∀ i,RealExpComplex E (fun z=>f z i))
    (hx : ∀ i,RealExpComplex E (fun z=>x z i)) :
    RealExpRegion E (fun z=>quarticArchWindowEquation
      (BinaryQuartic.ofCoeffs (r z)) (BinaryQuartic.ofCoeffs (f z)) (x z)) := by
  have he : ∀ a b : BinaryQuartic ℂ,a=b ↔ ∀ i,a.coeffs i=b.coeffs i := by
    intro a b
    constructor
    · rintro rfl _
      rfl
    · intro h
      simpa only [BinaryQuartic.ofCoeffs_coeffs] using congrArg BinaryQuartic.ofCoeffs (funext h)
  simp_rw [quarticArchWindowEquation,he]
  apply RealExpRegion.all
  intro i
  apply RealExpComplex.eq
  · simp only [BinaryQuartic.scaleCoeffs_coeffs,BinaryQuartic.coeffs_ofCoeffs]
    exact (((RealExpComplex.const 1).sub ((hx 0).pow 2) |>.sub ((hx 1).mul (hx 2))).pow 2).mul (hf i)
  · fin_cases i <;> simp [BinaryQuartic.coeffs,BinaryQuartic.substitute,BinaryQuartic.ofCoeffs]
    all_goals
      repeat' first
      | exact hr _
      | exact hx _
      | apply RealExpComplex.add
      | apply RealExpComplex.sub
      | apply RealExpComplex.mul
      | apply RealExpComplex.pow
      | exact RealExpComplex.const _

end Definability

variable {K : Type} [Field K] [NumberField K]

abbrev QuarticArchComplexCoefficients (K : Type) [Field K] := InfinitePlace K→Fin 5→ℂ
abbrev QuarticArchComplexParameters (K : Type) [Field K] := InfinitePlace K→Fin 3→ℂ

def quarticArchComplexCoefficients (r : QuarticArchSpace K) : QuarticArchComplexCoefficients K :=
  fun v=>(r v |>.map (Completion.extensionEmbedding v)).coeffs

def quarticArchWindowGraph (r f : QuarticArchComplexCoefficients K)
    (x : QuarticArchComplexParameters K) : Prop :=
  ∀ v : InfinitePlace K,(∀ i,‖x v i‖≤1/4) ∧ (v.IsReal → ∀ i,(x v i).im=0) ∧
    quarticArchWindowEquation (BinaryQuartic.ofCoeffs (r v)) (BinaryQuartic.ofCoeffs (f v)) (x v)

omit [NumberField K] in
theorem archWindow_extensionEmbedding_range (v : InfinitePlace K) (z : ℂ) :
    (∃ x : v.Completion,Completion.extensionEmbedding v x=z) ↔ (v.IsReal→z.im=0) := by
  constructor
  · rintro ⟨x,rfl⟩ hv
    rw [←Completion.extensionEmbeddingOfIsReal_apply hv]
    rfl
  · intro hz
    rcases isReal_or_isComplex v with hv|hv
    · obtain ⟨x,hx⟩ := Completion.surjective_extensionEmbeddingOfIsReal hv z.re
      refine ⟨x,?_⟩
      rw [←Completion.extensionEmbeddingOfIsReal_apply hv,hx]
      exact Complex.ext rfl (hz hv).symm
    · exact Completion.surjective_extensionEmbedding_of_isComplex hv z

omit [NumberField K] in
theorem archWindow_extensionEmbedding_equation (v : InfinitePlace K)
    (r f : BinaryQuartic v.Completion) (x : Fin 3→v.Completion) :
    quarticArchWindowEquation r f x ↔
      quarticArchWindowEquation (r.map (Completion.extensionEmbedding v))
        (f.map (Completion.extensionEmbedding v)) (Completion.extensionEmbedding v ∘ x) := by
  let φ := Completion.extensionEmbedding v
  unfold quarticArchWindowEquation
  rw [←(BinaryQuartic.map_injective φ).eq_iff,BinaryQuartic.map_scaleCoeffs,BinaryQuartic.map_substitute]
  simp only [map_sub,map_add,map_one,map_pow,map_mul]
  rfl

theorem quarticArchSmallWindowOrbit_iff_graph (r f : QuarticArchSpace K) :
    f∈quarticArchSmallWindowOrbit r ↔
      ∃ x,quarticArchWindowGraph (quarticArchComplexCoefficients r) (quarticArchComplexCoefficients f) x := by
  rw [quarticArchSmallWindowOrbit_iff]
  simp only [quarticArchWindowGraph,quarticArchComplexCoefficients,BinaryQuartic.ofCoeffs_coeffs]
  constructor
  · intro h
    choose x hx he using h
    refine ⟨fun v=>Completion.extensionEmbedding v ∘ x v,fun v=>⟨?_,?_,?_⟩⟩
    · intro i
      exact ((Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _).trans_le (hx v i)
    · intro hv i
      exact (archWindow_extensionEmbedding_range v _).mp ⟨_,rfl⟩ hv
    · exact (archWindow_extensionEmbedding_equation v _ _ _).mp (he v)
  · rintro ⟨x,hx⟩ v
    choose y hy using fun i=>(archWindow_extensionEmbedding_range v (x v i)).mpr (fun hv=>(hx v).2.1 hv i)
    refine ⟨y,fun i=>?_,?_⟩
    · rw [←(Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _),hy]
      exact (hx v).1 i
    · rw [archWindow_extensionEmbedding_equation,show Completion.extensionEmbedding v ∘ y=x v from funext hy]
      exact (hx v).2.2

theorem quarticArchWindowGraph_definable {E : Type} [AddCommGroup E] [Module ℝ E]
    (r f : E→QuarticArchComplexCoefficients K) (x : E→QuarticArchComplexParameters K)
    (hr : ∀ v i,RealExpComplex E (fun z=>r z v i))
    (hf : ∀ v i,RealExpComplex E (fun z=>f z v i))
    (hx : ∀ v i,RealExpComplex E (fun z=>x z v i)) :
    RealExpRegion E (fun z=>quarticArchWindowGraph (r z) (f z) (x z)) := by
  unfold quarticArchWindowGraph
  apply RealExpRegion.all
  intro v
  refine RealExpRegion.and ?_ (RealExpRegion.and ?_ ?_)
  · exact RealExpRegion.all _ (fun i=>RealExpRegion.le (hx v i).norm (RealExpScalar.const _))
  · by_cases hv : v.IsReal
    · simp only [hv,true_implies]
      exact RealExpRegion.all _ (fun i=>RealExpRegion.eq (hx v i).2 (RealExpScalar.const _))
    · simp only [hv,false_implies]
      exact RealExpRegion.truth
  · exact quarticArchWindowEquation_definable _ _ _ (hr v) (hf v) (hx v)

abbrev QuarticArchGraphSpace (K : Type) [Field K] :=
  QuarticArchComplexCoefficients K × QuarticArchComplexCoefficients K × QuarticArchComplexParameters K

theorem quarticArchWindowGraph_region :
    RealExpRegion (QuarticArchGraphSpace K) (fun z=>quarticArchWindowGraph z.1 z.2.1 z.2.2) := by
  let p (v : InfinitePlace K) (i : Fin 5) : QuarticArchComplexCoefficients K →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5=>ℂ) i).comp
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K=>Fin 5→ℂ) v)
  let t (v : InfinitePlace K) (i : Fin 3) : QuarticArchComplexParameters K →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℂ) i).comp
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K=>Fin 3→ℂ) v)
  let r := LinearMap.fst ℝ (QuarticArchComplexCoefficients K)
    (QuarticArchComplexCoefficients K × QuarticArchComplexParameters K)
  let q := LinearMap.snd ℝ (QuarticArchComplexCoefficients K)
    (QuarticArchComplexCoefficients K × QuarticArchComplexParameters K)
  let f := (LinearMap.fst ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp q
  let x := (LinearMap.snd ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp q
  exact quarticArchWindowGraph_definable (K:=K) (E:=QuarticArchGraphSpace K)
    Prod.fst (fun z=>z.2.1) (fun z=>z.2.2)
    (fun v i=>RealExpComplex.linear ((p v i).comp r))
    (fun v i=>RealExpComplex.linear ((p v i).comp f))
    (fun v i=>RealExpComplex.linear ((t v i).comp x))

end SelmerRank


