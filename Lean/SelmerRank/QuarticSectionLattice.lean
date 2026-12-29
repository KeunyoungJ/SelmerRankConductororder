import SelmerRank.QuarticSectionBounds

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint

variable {K : Type} [Field K] [NumberField K]

abbrev ArchQuarticParams (K : Type) [Field K] [NumberField K] :=
  (ℝ × ℝ) × (ℝ × ℝ) × ArchSectionMatrix K × ArchQuarticMixed K

abbrev ArchQuarticInput (K : Type) [Field K] [NumberField K] :=
  ArchQuarticParams K × (ArchQuarticIndex K → ℝ)

theorem archQuarticIndex_card : Fintype.card (ArchQuarticIndex K) = 5*Module.finrank ℚ K := by
  rw [Fintype.card_prod,Fintype.card_fin,archCoordinates_index_card]

def quarticFromCoordinates (K : Type) [Field K] [NumberField K] :
    (ArchQuarticIndex K → ℝ) →ₗ[ℝ] ArchQuarticMixed K :=
  LinearMap.pi fun i => (stdBasis K).equivFunL.symm.toLinearMap.comp
    (LinearMap.pi fun j => LinearMap.proj (R:=ℝ) (φ:=fun _ : ArchQuarticIndex K => ℝ) (i,j))

theorem quarticFromCoordinates_repr (x : ArchQuarticIndex K → ℝ) (i : Fin 5) (j : index K) :
    (stdBasis K).repr (quarticFromCoordinates K x i) j = x (i,j) :=
  congrFun ((stdBasis K).equivFunL.apply_symm_apply (fun k => x (i,k))) j

def translatedQuartic (K : Type) [Field K] [NumberField K] :
    ArchQuarticInput K →ₗ[ℝ] ArchQuarticMixed K := by
  let p := LinearMap.fst ℝ (ArchQuarticParams K) (ArchQuarticIndex K → ℝ)
  let t := (LinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × ArchSectionMatrix K × ArchQuarticMixed K)).comp p
  let u := (LinearMap.snd ℝ (ℝ × ℝ) (ArchSectionMatrix K × ArchQuarticMixed K)).comp t
  exact (quarticFromCoordinates K).comp (LinearMap.snd ℝ _ _) +
    (LinearMap.snd ℝ (ArchSectionMatrix K) (ArchQuarticMixed K)).comp u

/-- Parameters are Z, T, scale, coefficient bound, matrix and translation.
The box makes every fiber bounded even at singular matrix parameters. -/
def quarticWindowFamily (σ b : ArchSectionLabels K) (z : ArchQuarticInput K) : Prop :=
  (∀ v i, normAtPlace v (translatedQuartic K z i) ≤ z.1.2.1.2) ∧
    archWindowCut σ b z.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.2.1
      (archQuarticMixedCoeffs (translatedQuartic K z))

def quarticWindowFamilyGraph (σ b : ArchSectionLabels K) (z : ArchQuarticInput K × ArchCutWitness K) :
    Prop :=
  (∀ v i, normAtPlace v (translatedQuartic K z.1 i) ≤ z.1.1.2.1.2) ∧
    archWindowCutGraph σ b z.1.1.1.1 z.1.1.1.2 z.1.1.2.1.1 z.1.1.2.2.1
      (archQuarticMixedCoeffs (translatedQuartic K z.1)) z.2

theorem quarticWindowFamily_iff (σ b : ArchSectionLabels K) (z : ArchQuarticInput K) :
    quarticWindowFamily σ b z ↔ ∃ w, quarticWindowFamilyGraph σ b (z,w) := by
  unfold quarticWindowFamily quarticWindowFamilyGraph archWindowCut
  exact exists_and_left.symm

theorem quarticWindowFamilyGraph_definable (σ b : ArchSectionLabels K) :
    RealExpRegion (ArchQuarticInput K × ArchCutWitness K) (quarticWindowFamilyGraph σ b) := by
  let p := LinearMap.fst ℝ (ArchQuarticParams K) (ArchQuarticIndex K → ℝ)
  let u := (LinearMap.fst ℝ (ℝ × ℝ) ((ℝ × ℝ) × ArchSectionMatrix K × ArchQuarticMixed K)).comp p
  let t := (LinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × ArchSectionMatrix K × ArchQuarticMixed K)).comp p
  let d := (LinearMap.fst ℝ (ℝ × ℝ) (ArchSectionMatrix K × ArchQuarticMixed K)).comp t
  let a := (LinearMap.snd ℝ (ℝ × ℝ) (ArchSectionMatrix K × ArchQuarticMixed K)).comp t
  let m := (LinearMap.fst ℝ (ArchSectionMatrix K) (ArchQuarticMixed K)).comp a
  let co (i : Fin 5) := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5 => mixedSpace K) i).comp
    (translatedQuartic K)
  let pr (v : InfinitePlace K) (i j : Fin 5) : ArchSectionMatrix K →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5 => ℂ) j).comp
      ((LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5 => Fin 5 → ℂ) i).comp
        (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Fin 5 → Fin 5 → ℂ) v))
  let e := LinearMap.fst ℝ (ArchQuarticInput K) (ArchCutWitness K)
  let Z := (LinearMap.fst ℝ ℝ ℝ).comp u
  let T := (LinearMap.snd ℝ ℝ ℝ).comp u
  let s := (LinearMap.fst ℝ ℝ ℝ).comp d
  let R := (LinearMap.snd ℝ ℝ ℝ).comp d
  unfold quarticWindowFamilyGraph
  refine RealExpRegion.and ?_
    (archWindowCutGraph_definable σ b Z T s m (archQuarticMixedCoeffs ∘ translatedQuartic K)
      (.linear Z) (.linear T) (.linear s) (fun v i j => RealExpComplex.linear ((pr v i j).comp m))
      (fun v i => RealExpComplex.linear ((archMixedLinear v).comp (co i))))
  exact RealExpRegion.all _ fun v => RealExpRegion.all _ fun i =>
    RealExpRegion.le ((normAtPlace_definable v).comp ((co i).comp e)) (.linear (R.comp e))

theorem quarticWindowFamily_measurable (σ b : ArchSectionLabels K) :
    MeasurableSet {z | quarticWindowFamily σ b z} := by
  let : BorelSpace (mixedSpace K) := inferInstance
  let : BorelSpace (ArchQuarticMixed K) := inferInstance
  let : BorelSpace (ArchSectionMatrix K) := inferInstance
  let : BorelSpace (ArchSectionMatrix K × ArchQuarticMixed K) := inferInstance
  let : BorelSpace ((ℝ × ℝ) × ArchSectionMatrix K × ArchQuarticMixed K) := inferInstance
  let : BorelSpace (ArchQuarticParams K) := inferInstance
  simp_rw [quarticWindowFamily_iff]
  exact (quarticWindowFamilyGraph_definable σ b).measurableSet_projection

theorem quarticWindowFamily_box (σ b : ArchSectionLabels K) (t : ArchQuarticParams K)
    (x : ArchQuarticIndex K → ℝ) (hx : quarticWindowFamily σ b (t,x)) (j : ArchQuarticIndex K) :
    |x j + (stdBasis K).repr (t.2.2.2 j.1) j.2| ≤ t.2.1.2 := by
  let a := translatedQuartic K (t,x) j.1
  have ha : ‖a‖ ≤ t.2.1.2 := by
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.sup'_le _ _ fun v _ => hx.1 v j.1
  have h : |(stdBasis K).repr a j.2| ≤ ‖a‖ := archCoordinates_left_bound (a,0) j.2
  change |(stdBasis K).repr (quarticFromCoordinates K x j.1+t.2.2.2 j.1) j.2| ≤ ‖a‖ at h
  rw [map_add,Finsupp.add_apply,quarticFromCoordinates_repr] at h
  exact h.trans ha

theorem quarticWindowFamily_bounded (σ b : ArchSectionLabels K) (t : ArchQuarticParams K) :
    Bornology.IsBounded {x | quarticWindowFamily σ b (t,x)} := by
  let c := fun j : ArchQuarticIndex K => (stdBasis K).repr (t.2.2.2 j.1) j.2
  apply (isCompact_univ_pi (fun j => isCompact_Icc
    (a := -c j-t.2.1.2) (b := -c j+t.2.1.2))).isBounded.subset
  intro x hx j _
  have h : |x j + c j| ≤ t.2.1.2 := quarticWindowFamily_box σ b t x hx j
  rw [abs_le] at h
  exact Set.mem_Icc.mpr ⟨by linarith,by linarith⟩

/-- On any compact set of group parameters the box can be chosen uniformly,
and is redundant on the actual translated orbit family. -/
theorem quarticWindowFamily_actual (G : Set (QuarticArchGroup K)) (hG : IsCompact G) :
    ∃ R : ℝ, 0 < R ∧ ∀ g ∈ G, ∀ (σ b : ArchSectionLabels K) (Z T : ℝ) (hZ : 0 < Z)
      (a : ArchQuarticMixed K) (x : ArchQuarticIndex K → ℝ),
      quarticWindowFamily σ b (((Z,T),(archQuarticScale K Z,R*archQuarticScale K Z),
        archActionMatrix g⁻¹,a),x) ↔
      ∃ (p : ArchPair K) (hp : p ∈ archConductorCut Z T),
        archActualWindow σ b p hp.1.1 (archQuarticScale K Z) (archQuarticScale_pos K hZ)
          g (archQuarticOfMixed (quarticFromCoordinates K x+a)) := by
  obtain ⟨R,hr,h⟩ := archMixedCut_box G hG
  refine ⟨R,hr,?_⟩
  intro g hg σ b Z T hZ a x
  rw [←archWindowCut_iff σ b Z T _ (archQuarticScale_pos K hZ),archQuarticOfMixed_coeffs]
  exact ⟨fun hx => hx.2,fun hx => ⟨h g hg σ b Z T hZ _ hx,hx⟩⟩

end SelmerRank.QuarticPoint
