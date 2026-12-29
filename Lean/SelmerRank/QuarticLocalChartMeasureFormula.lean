import SelmerRank.QuarticLocalFieldHaar
import SelmerRank.QuarticRecordPlaceWeight
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Homeomorph.Lemmas
import SelmerRank.QuarticChartFamily
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Set NumberField Matrix Filter
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)


/-- Published input, J.-I. Igusa, An Introduction to the Theory of Local Zeta
Functions, AMS/IP Studies in Advanced Mathematics 14 (2000), Proposition 7.4.1,
p. 111, https://rcluckers.perso.math.cnrs.fr/prints/Igusa.pdf#page=124 .
The local formula on bianalytic neighborhoods is specialized to dimensions
two and five, an injective compact open domain, and constant positive
Jacobian norm. For any Borel subset, use a finite neighborhood subcover,
disjointify and add the equalities. The completion norm is normalized by
the residue field size, and each coordinate gives the valuation ring mass one. -/
def IgusaLocalChangeOfVariablesInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K) (ι : Type) [Fintype ι], Fintype.card ι=2 ∨ Fintype.card ι=5 →
    ∀ (φ : (ι → LocalField v) → ι → LocalField v) (U : Set (ι → LocalField v)) (d : ℝ),
      IsOpen U → IsCompact U → InjOn φ U → 0<d →
      (∀ x ∈ U, AnalyticAt (LocalField v) φ x ∧
        ∃ L : (ι → LocalField v) →L[LocalField v] (ι → LocalField v),
          HasStrictFDerivAt φ L x ∧ ‖L.det‖=d) →
      ∀ A ⊆ U, MeasurableSet A →
        let μ := Measure.pi (fun _ : ι => localFieldHaar v)
        μ (φ '' A) = ENNReal.ofReal d * μ A

def quarticChartAxisHaar : Measure (QuarticChartAxis → LocalField v) :=
  Measure.pi (fun _ : QuarticChartAxis => localFieldHaar v)

def quarticChartBox (D : Set (Fin 3 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :
    Set (QuarticChartAxis → LocalField v) :=
  {x | x ∘ Sum.inl ∈ D ∧ x ∘ Sum.inr ∈ S}

theorem quarticChartBox_isOpen {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)}
    (hD : IsOpen D) (hS : IsOpen S) : IsOpen (quarticChartBox v D S) :=
  (hD.prod hS).preimage (Homeomorph.sumPiEquivProdPi (Fin 3) (Fin 2)
    (fun _ => LocalField v)).continuous

theorem quarticChartBox_isCompact {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)}
    (hD : IsCompact D) (hS : IsCompact S) : IsCompact (quarticChartBox v D S) :=
  (Homeomorph.sumPiEquivProdPi (Fin 3) (Fin 2) (fun _=>LocalField v)).isCompact_preimage.mpr
    (hD.prod hS)

theorem quarticChartBox_measurable {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)}
    (hD : MeasurableSet D) (hS : MeasurableSet S) : MeasurableSet (quarticChartBox v D S) :=
  (hD.prod hS).preimage (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin 3 ⊕ Fin 2 => LocalField v)).measurable

theorem quarticChartBox_mass (D : Set (Fin 3 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :
    quarticChartAxisHaar v (quarticChartBox v D S) = localFieldVectorHaar v 3 D * localFieldVectorHaar v 2 S := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 2 => LocalField v)
  have he : MeasurePreserving e (quarticChartAxisHaar v)
      ((localFieldVectorHaar v 3).prod (localFieldVectorHaar v 2)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 2 => localFieldHaar v)
  exact (he.measure_preimage_emb e.measurableEmbedding (D ×ˢ S)).trans (Measure.prod_prod D S)

def quarticChartCoeffs (x : QuarticChartAxis → LocalField v) : Fin 5 → LocalField v :=
  x ∘ quarticChartAugmentIndex.symm

theorem quarticChartCoeffs_continuous : Continuous (quarticChartCoeffs v) := by
  unfold quarticChartCoeffs
  fun_prop

theorem quarticChartCoeffs_mass (A : Set (QuarticChartAxis → LocalField v)) :
    localFieldVectorHaar v 5 (quarticChartCoeffs v '' A)=quarticChartAxisHaar v A := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 5 => LocalField v) quarticChartAugmentIndex
  have he : MeasurePreserving e (quarticChartAxisHaar v) (localFieldVectorHaar v 5) :=
    measurePreserving_piCongrLeft (fun _ : Fin 5 => localFieldHaar v) quarticChartAugmentIndex
  have hf : quarticChartCoeffs v=e := by
    funext x i
    obtain ⟨j,rfl⟩ := quarticChartAugmentIndex.surjective i
    simp [quarticChartCoeffs,e,MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hf,←he.measure_preimage_emb e.measurableEmbedding,
    Set.preimage_image_eq _ e.injective]

theorem localFieldVectorHaar_integral (n : ℕ) (A : Set (Fin n → LocalField v))
    (hm : MeasurableSet A) (hi : ∀ x ∈ A, ∀ i, x i ∈ LocalIntegers v) :
    localVectorHaar v n {x | (fun i => (x i : LocalField v)) ∈ A}=localFieldVectorHaar v n A := by
  let f := fun x : Fin n → LocalIntegers v => fun i => (x i : LocalField v)
  have hf : Measurable f := by unfold f; fun_prop
  have hsub : A ⊆ Set.pi Set.univ (fun _=> (LocalIntegers v : Set (LocalField v))) :=
    fun x hx i _ => hi x hx i
  change localVectorHaar v n (f ⁻¹' A)=_
  rw [←Measure.map_apply hf hm,show Measure.map f (localVectorHaar v n) = _ from localFieldVectorHaar_map v n,
    Measure.restrict_apply hm, Set.inter_eq_self_of_subset_left hsub]

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticFieldVectorPair (z : Fin 5 → LocalField v) : Fin 2 → LocalField v :=
  quarticNormalizedInvariantPair (BinaryQuartic.ofCoeffs z)

theorem quarticVectorPair_continuous_generic {F : Type} [NontriviallyNormedField F] :
    Continuous (fun z : Fin 5 → F => quarticNormalizedInvariantPair (BinaryQuartic.ofCoeffs z)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [quarticNormalizedInvariantPair,
    BinaryQuartic.normalizedA,BinaryQuartic.normalizedB,BinaryQuartic.I,BinaryQuartic.J,
    BinaryQuartic.ofCoeffs] <;> fun_prop

theorem quarticFieldVectorPair_continuous : Continuous (quarticFieldVectorPair v) :=
  quarticVectorPair_continuous_generic

def quarticLocalChartRegion (m : QuarticChartFamily (LocalField v))
    (G H : Matrix (Fin 2) (Fin 2) (LocalField v))
    (D : Set (Fin 3 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :
    Set (Fin 5 → LocalField v) :=
  quarticChartCoeffs v '' (m.chart G H '' quarticChartBox v D S)

/-- Conditions on one compact open injective piece of the two local charts.
The norm d of the parameter Jacobian is constant on the chosen neighborhood. -/
structure QuarticLocalChartPiece (m : QuarticChartFamily (LocalField v))
    (G H : Matrix (Fin 2) (Fin 2) (LocalField v))
    (D : Set (Fin 3 → LocalField v)) (S : Set (Fin 2 → LocalField v)) (d : ℝ) : Prop where
  detG : G.det≠0
  detH : H.det≠0
  openD : IsOpen D
  compactD : IsCompact D
  openS : IsOpen S
  compactS : IsCompact S
  unitD : ∀ t∈D, ‖t 0 - t 1*t 2‖=1
  pos : 0<d
  jacS : ∀ s∈S, ‖m.jac s‖=d
  injS : InjOn m.parameters S
  injChart : InjOn (m.chart G H) (quarticChartBox v D S)

namespace QuarticLocalChartPiece
variable {v : FinitePrime K}
variable {m : QuarticChartFamily (LocalField v)}
    {G H : Matrix (Fin 2) (Fin 2) (LocalField v)}
    {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)} {d : ℝ}
    (h : QuarticLocalChartPiece v m G H D S d)

theorem parameter_analytic (m : QuarticChartFamily (LocalField v)) (s : Fin 2 → LocalField v) :
    AnalyticAt (LocalField v) m.parameters s := by
  cases m with
  | trivial => exact quarticTrivialParameterMap_analyticAt _
  | pointY r => exact quarticPointYParameterMap_analyticAt r _
  | pointX => exact quarticPointXParameterMap_analyticAt _

theorem parameter_continuous (m : QuarticChartFamily (LocalField v)) :
    Continuous m.parameters :=
  continuous_iff_continuousAt.mpr fun s => (parameter_analytic m s).continuousAt

include h

theorem den_norm (x : QuarticChartAxis → LocalField v) (hx : x ∈ quarticChartBox v D S) :
    ‖quarticChartDen x‖=1 := by
  unfold quarticChartDen
  exact h.unitD (x ∘ Sum.inl) hx.1

theorem den_ne (x : QuarticChartAxis → LocalField v) (hx : x ∈ quarticChartBox v D S) :
    quarticChartDen x ≠ 0 :=
  norm_ne_zero_iff.mp ((h.den_norm x hx).trans_ne one_ne_zero)

theorem chart_analytic (x : QuarticChartAxis → LocalField v) (hx : x ∈ quarticChartBox v D S) :
    AnalyticAt (LocalField v) (m.chart G H) x :=
  (m.analytic x G H h.detG h.detH (h.den_ne x hx)).1

theorem compact_region : IsCompact (quarticLocalChartRegion v m G H D S) :=
  ((quarticChartBox_isCompact v h.compactD h.compactS).image_of_continuousOn
    (fun x hx => (h.chart_analytic x hx).continuousAt.continuousWithinAt)).image
      (quarticChartCoeffs_continuous v)

theorem chart_det_norm (x : QuarticChartAxis → LocalField v) (hx : x ∈ quarticChartBox v D S) :
    ∃ L : (QuarticChartAxis → LocalField v) →L[LocalField v] (QuarticChartAxis → LocalField v),
      HasStrictFDerivAt (m.chart G H) L x ∧ ‖L.det‖=‖(3072:LocalField v)‖*d := by
  obtain ⟨L,hL,he⟩ := m.chart_derivative x G H h.detG h.detH (h.den_ne x hx)
  refine ⟨L,hL,?_⟩
  rw [he,norm_mul,norm_mul,norm_pow,norm_inv,h.den_norm x hx,inv_one,one_pow,mul_one,h.jacS (x ∘ Sum.inr) hx.2]

theorem parameter_mass (hI : IgusaLocalChangeOfVariablesInput K)
    {T : Set (Fin 2 → LocalField v)} (hT : T ⊆ S) (hm : MeasurableSet T) :
    localFieldVectorHaar v 2 (m.parameters '' T) = ENNReal.ofReal d * localFieldVectorHaar v 2 T := by
  refine hI v (Fin 2) (.inl (Fintype.card_fin _)) m.parameters S d
    h.openS h.compactS h.injS h.pos ?_ T hT hm
  intro s hs
  obtain ⟨L,hL,he⟩ := m.parameter_derivative s
  exact ⟨parameter_analytic _ _,L,hL,by rw [he,h.jacS _ hs]⟩

theorem subregion_mass (hI : IgusaLocalChangeOfVariablesInput K)
    {T : Set (Fin 2 → LocalField v)} (hT : T ⊆ S) (hm : MeasurableSet T) :
    localFieldVectorHaar v 5 (quarticLocalChartRegion v m G H D T) =
      ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D *
        localFieldVectorHaar v 2 (m.parameters '' T) := by
  have hsub : quarticChartBox v D T ⊆ quarticChartBox v D S :=
    fun _ hx => ⟨hx.1, hT hx.2⟩
  have hpos : 0<‖(3072:LocalField v)‖*d := mul_pos (norm_pos_iff.mpr (by norm_num)) h.pos
  have hvol := hI v QuarticChartAxis (.inr (by simp [QuarticChartAxis])) (m.chart G H)
    (quarticChartBox v D S) (‖(3072:LocalField v)‖*d)
    (quarticChartBox_isOpen v h.openD h.openS) (quarticChartBox_isCompact v h.compactD h.compactS)
    h.injChart hpos (fun x hx => ⟨h.chart_analytic x hx,h.chart_det_norm x hx⟩)
    (quarticChartBox v D T) hsub (quarticChartBox_measurable v h.openD.measurableSet hm)
  change quarticChartAxisHaar v _ = ENNReal.ofReal _ * quarticChartAxisHaar v _ at hvol
  rw [quarticLocalChartRegion,quarticChartCoeffs_mass,hvol,ENNReal.ofReal_mul (norm_nonneg _),
    quarticChartBox_mass,h.parameter_mass hI hT hm]
  ac_rfl

theorem region_slice (A : Set (Fin 2 → LocalField v)) :
    quarticLocalChartRegion v m G H D S ∩ quarticFieldVectorPair v ⁻¹' A =
      quarticLocalChartRegion v m G H D (S ∩ m.parameters ⁻¹' A) := by
  have he (x : QuarticChartAxis → LocalField v) (hx : x ∈ quarticChartBox v D S) :
      quarticFieldVectorPair v (quarticChartCoeffs v (m.chart G H x))=m.parameters (x ∘ Sum.inr) :=
    m.invariants x G H h.detG h.detH (h.den_ne x hx)
  ext y
  constructor
  · rintro ⟨⟨z,⟨x,hx,rfl⟩,rfl⟩,ha⟩
    exact ⟨_,⟨x,⟨hx.1,hx.2,by rwa [Set.mem_preimage,←he x hx]⟩,rfl⟩,rfl⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    have hx' : x ∈ quarticChartBox v D S := ⟨hx.1,hx.2.1⟩
    exact ⟨⟨_,⟨x,hx',rfl⟩,rfl⟩,by rw [Set.mem_preimage,he x hx']; exact hx.2.2⟩

theorem field_mass (hI : IgusaLocalChangeOfVariablesInput K)
    {A : Set (Fin 2 → LocalField v)} (hA : MeasurableSet A) :
    localFieldVectorHaar v 5 (quarticLocalChartRegion v m G H D S ∩ quarticFieldVectorPair v ⁻¹' A) =
      ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D *
        localFieldVectorHaar v 2 ((m.parameters '' S) ∩ A) := by
  rw [h.region_slice A,h.subregion_mass hI inter_subset_left
    (h.openS.measurableSet.inter (hA.preimage (parameter_continuous m).measurable)),
    Set.image_inter_preimage]

end QuarticLocalChartPiece
end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticLocalVectorPair (x : Fin 5 → LocalIntegers v) : Fin 2 → LocalField v :=
  quarticNormalizedInvariantPair (quarticLocalVectorModel v x)

theorem quarticLocalVectorPair_continuous : Continuous (quarticLocalVectorPair v) :=
  (quarticFieldVectorPair_continuous v).comp
    (show Continuous (fun x : Fin 5 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)

def quarticIntegralChartRegion (m : QuarticChartFamily (LocalField v))
    (G H : Matrix (Fin 2) (Fin 2) (LocalField v))
    (D : Set (Fin 3 → LocalField v)) (S : Set (Fin 2 → LocalField v)) :
    Set (Fin 5 → LocalIntegers v) :=
  (fun x : Fin 5 → LocalIntegers v => fun i => (x i : LocalField v)) ⁻¹'
     quarticLocalChartRegion v m G H D S

namespace QuarticLocalChartPiece
variable {v : FinitePrime K} {m : QuarticChartFamily (LocalField v)}
    {G H : Matrix (Fin 2) (Fin 2) (LocalField v)}
    {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)} {d : ℝ}
    (h : QuarticLocalChartPiece v m G H D S d)
include h

theorem measurable_integral_region :
    MeasurableSet (quarticIntegralChartRegion v m G H D S) :=
  h.compact_region.isClosed.measurableSet.preimage
    (show Measurable (fun x : Fin 5 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)

theorem integral_mass (hI : IgusaLocalChangeOfVariablesInput K)
    (hi : ∀ y∈quarticLocalChartRegion v m G H D S, (BinaryQuartic.ofCoeffs y).IsLocalIntegral v)
    {A : Set (Fin 2 → LocalField v)} (hA : MeasurableSet A) :
    localVectorHaar v 5 (quarticIntegralChartRegion v m G H D S ∩ quarticLocalVectorPair v ⁻¹' A) =
      ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D *
        localFieldVectorHaar v 2 ((m.parameters '' S) ∩ A) := by
  rw [←h.field_mass hI hA]
  refine localFieldVectorHaar_integral v 5 _
    (h.compact_region.isClosed.measurableSet.inter
      (hA.preimage (quarticFieldVectorPair_continuous v).measurable)) ?_
  intro x hx i
  have hcoeff := (quarticIntegral_iff_coeffs v _).mp (hi x hx.1)
  rw [BinaryQuartic.coeffs_ofCoeffs] at hcoeff
  exact hcoeff i

theorem weighted_mass (hI : IgusaLocalChangeOfVariablesInput K)
    (hi : ∀ y∈quarticLocalChartRegion v m G H D S, (BinaryQuartic.ofCoeffs y).IsLocalIntegral v)
    (a : IntegralContent K) (w : ℝ)
    (hw : ∀ x∈quarticIntegralChartRegion v m G H D S, quarticVectorPlaceWeight v a x=w)
    {A : Set (Fin 2 → LocalField v)} (hA : MeasurableSet A) :
    (∫⁻ x in quarticIntegralChartRegion v m G H D S ∩ quarticLocalVectorPair v ⁻¹' A,
        ENNReal.ofReal (quarticVectorPlaceWeight v a x) ∂localVectorHaar v 5) =
      ENNReal.ofReal w * (ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D *
        localFieldVectorHaar v 2 ((m.parameters '' S) ∩ A)) := by
  have hm := h.measurable_integral_region.inter (hA.preimage (quarticLocalVectorPair_continuous v).measurable)
  rw [setLIntegral_congr_fun hm (g:=fun _=>ENNReal.ofReal w) (fun x hx => congrArg ENNReal.ofReal (hw x hx.1)),
    setLIntegral_const,h.integral_mass hI hi hA]

end QuarticLocalChartPiece
end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def quarticIntegralPairCast (p : LocalIntegers v × LocalIntegers v) : Fin 2 → LocalField v :=
  ![(p.1:LocalField v),(p.2:LocalField v)]

theorem quarticIntegralPairCast_mass {B : Set (Fin 2 → LocalField v)}
    (hm : MeasurableSet B) (hi : ∀ y∈B, ∀ j, y j∈LocalIntegers v) :
    localPairHaar v (quarticIntegralPairCast v ⁻¹' B) = localFieldVectorHaar v 2 B := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => LocalIntegers v)
  have he : MeasurePreserving e (localVectorHaar v 2) (localPairHaar v) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => localHaar v)
  rw [←he.measure_preimage_emb e.measurableEmbedding,←localFieldVectorHaar_integral v 2 B hm hi]
  congr 1
  ext x
  have h : quarticIntegralPairCast v (e x) = fun i => (x i : LocalField v) := by
    funext i
    fin_cases i <;> rfl
  exact iff_of_eq (congrArg (fun y => y∈B) h)

theorem localFieldVectorHaar_image (n : ℕ) (B : Set (Fin n → LocalIntegers v))
    (hb : IsCompact B) :
    localFieldVectorHaar v n ((fun x : Fin n → LocalIntegers v => fun i => (x i : LocalField v)) '' B) =
      localVectorHaar v n B := by
  let ι := fun x : Fin n → LocalIntegers v => fun i => (x i : LocalField v)
  have hc : Continuous ι := by unfold ι; fun_prop
  have hi : Function.Injective ι := by
    intro x y hxy
    exact funext fun i => Subtype.ext (congrFun hxy i)
  have hmem : ∀ x ∈ ι '' B, ∀ i, x i ∈ LocalIntegers v := by
    rintro x ⟨y,_,rfl⟩ i
    exact (y i).property
  change localFieldVectorHaar v n (ι '' B)=_
  rw [←localFieldVectorHaar_integral v n (ι '' B) (hb.image hc).isClosed.measurableSet hmem]
  change localVectorHaar v n (ι ⁻¹' (ι '' B)) = _
  rw [Set.preimage_image_eq _ hi]

end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
namespace QuarticLocalChartPiece
variable {v : FinitePrime K} {m : QuarticChartFamily (LocalField v)}
    {G H : Matrix (Fin 2) (Fin 2) (LocalField v)}
    {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)} {d : ℝ}
    (h : QuarticLocalChartPiece v m G H D S d)
include h

theorem weighted_map (hI : IgusaLocalChangeOfVariablesInput K)
    (hi : ∀ y∈quarticLocalChartRegion v m G H D S, (BinaryQuartic.ofCoeffs y).IsLocalIntegral v)
    (a : IntegralContent K) (w : ℝ)
    (hw : ∀ x∈quarticIntegralChartRegion v m G H D S, quarticVectorPlaceWeight v a x=w) :
    Measure.map (quarticLocalVectorPair v)
      (((localVectorHaar v 5).restrict (quarticIntegralChartRegion v m G H D S)).withDensity
        (fun x => ENNReal.ofReal (quarticVectorPlaceWeight v a x))) =
      (ENNReal.ofReal w * ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) := by
  ext A hA
  have hf := (quarticLocalVectorPair_continuous v).measurable
  rw [Measure.map_apply hf hA,withDensity_apply _ (hA.preimage hf),
    Measure.restrict_restrict (hA.preimage hf),Set.inter_comm _ (quarticIntegralChartRegion _ _ _ _ _ _),
    h.weighted_mass hI hi a w hw hA,Measure.smul_apply,Measure.restrict_apply hA,
    Set.inter_comm A,smul_eq_mul]
  ac_rfl

theorem weighted_mass_pair (hI : IgusaLocalChangeOfVariablesInput K)
    (hi : ∀ y∈quarticLocalChartRegion v m G H D S, (BinaryQuartic.ofCoeffs y).IsLocalIntegral v)
    (hp : ∀ y∈m.parameters '' S, ∀ i, y i∈LocalIntegers v)
    (a : IntegralContent K) (w : ℝ)
    (hw : ∀ x∈quarticIntegralChartRegion v m G H D S, quarticVectorPlaceWeight v a x=w)
    {A : Set (Fin 2 → LocalField v)} (hA : MeasurableSet A) :
    (∫⁻ x in quarticIntegralChartRegion v m G H D S ∩ quarticLocalVectorPair v ⁻¹' A,
        ENNReal.ofReal (quarticVectorPlaceWeight v a x) ∂localVectorHaar v 5) =
      ENNReal.ofReal w * (ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D *
        localPairHaar v (quarticIntegralPairCast v ⁻¹' ((m.parameters '' S) ∩ A))) := by
  rw [h.weighted_mass hI hi a w hw hA,quarticIntegralPairCast_mass v
    ((h.compactS.image (parameter_continuous m)).isClosed.measurableSet.inter hA)
    (fun y hy => hp y hy.1)]

theorem region_open : IsOpen (quarticLocalChartRegion v m G H D S) := by
  let U := quarticChartBox v D S
  have hu : IsOpen U := quarticChartBox_isOpen v h.openD h.openS
  have him : IsOpen (m.chart G H '' U) := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨x,hx,rfl⟩
    have hj : m.jac (x ∘ Sum.inr) ≠ 0 :=
      norm_ne_zero_iff.mp ((h.jacS (x ∘ Sum.inr) hx.2).trans_ne h.pos.ne')
    obtain ⟨⟨e,he,he'⟩,_⟩ := m.open_charts x G H h.detG h.detH (h.den_ne x hx) hj
    refine ⟨e '' (U ∩ e.source),?_,e.isOpen_image_of_subset_source
      (hu.inter e.open_source) inter_subset_right,⟨x,⟨hx,he⟩,by rw [he']⟩⟩
    rw [he']
    exact Set.image_mono inter_subset_left
  let e : (QuarticChartAxis → LocalField v) ≃ₜ (Fin 5 → LocalField v) :=
    { toFun := quarticChartCoeffs v
      invFun := fun z => z ∘ quarticChartAugmentIndex
      left_inv := fun z => funext fun i => by simp [quarticChartCoeffs]
      right_inv := fun z => funext fun i => by simp [quarticChartCoeffs]
      continuous_toFun := quarticChartCoeffs_continuous v
      continuous_invFun := by fun_prop }
  exact e.isOpenMap _ him

theorem integral_region_open : IsOpen (quarticIntegralChartRegion v m G H D S) :=
  h.region_open.preimage
    (show Continuous (fun x : Fin 5 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)

theorem integral_region_closed : IsClosed (quarticIntegralChartRegion v m G H D S) :=
  h.compact_region.isClosed.preimage
    (show Continuous (fun x : Fin 5 → LocalIntegers v => fun i => (x i : LocalField v)) by fun_prop)

end QuarticLocalChartPiece
end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem localFieldVector_compact_open_nhds {n : ℕ} {s : Fin n → LocalField v}
    {U : Set (Fin n → LocalField v)} (hU : U ∈ 𝓝 s) :
    ∃ S ⊆ U, s ∈ S ∧ IsOpen S ∧ IsCompact S := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨Metric.closedBall s r,hsub,Metric.mem_closedBall_self hr.le,?_,isCompact_closedBall s r⟩
  rw [closedBall_pi s hr.le]
  exact isOpen_set_pi Set.finite_univ fun i _ => IsUltrametricDist.isOpen_closedBall (s i) hr.ne'

namespace QuarticLocalChartPiece
variable {v : FinitePrime K}

theorem norm_level_open {X : Type} [TopologicalSpace X] {f : X → LocalField v}
    (hf : Continuous f) {d : ℝ} (hd : d ≠ 0) :
    IsOpen {x | ‖f x‖=d} := by
  simpa [Metric.sphere] using (IsUltrametricDist.isOpen_sphere (0 : LocalField v) hd).preimage hf

theorem section_neighborhood (m : QuarticChartFamily (LocalField v))
    {s : Fin 2 → LocalField v} (hj : m.jac s ≠ 0)
    {U : Set (Fin 2 → LocalField v)} (hU : U ∈ 𝓝 s) :
    ∃ S ⊆ U, s ∈ S ∧ IsOpen S ∧ IsCompact S ∧
      (∀ z∈S, ‖m.jac z‖=‖m.jac s‖) ∧ InjOn m.parameters S ∧ IsOpen (m.parameters '' S) := by
  have hc : Continuous m.jac := by cases m <;> simp only [QuarticChartFamily.jac] <;> fun_prop
  have hn := norm_level_open hc (norm_ne_zero_iff.mpr hj)
  obtain ⟨e,hs,he⟩ := QuarticChartFamily.open_chart_of_det (m.parameter_derivative s) hj
  obtain ⟨S,hsub,hS,hopen,hcpt⟩ := localFieldVector_compact_open_nhds v
    (inter_mem hU (inter_mem (hn.mem_nhds (show s ∈ _ from rfl)) (e.open_source.mem_nhds hs)))
  have heS : S ⊆ e.source := fun _ hz => (hsub hz).2.2
  rw [←he]
  exact ⟨S,fun _ hz => (hsub hz).1,hS,hopen,hcpt,fun _ hz => (hsub hz).2.1,
    e.injOn.mono heS,e.isOpen_image_of_subset_source hopen heS⟩

end QuarticLocalChartPiece
end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

namespace QuarticLocalChartPiece
variable {v : FinitePrime K}
    {m : QuarticChartFamily (LocalField v)}
    {G H : Matrix (Fin 2) (Fin 2) (LocalField v)}
    {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)} {d : ℝ}

theorem exists_piece (x : QuarticChartAxis → LocalField v)
    (hG : G.det ≠ 0) (hH : H.det ≠ 0)
    (hd : ‖quarticChartDen x‖ = 1) (hj : m.jac (x ∘ Sum.inr) ≠ 0)
    {U : Set (QuarticChartAxis → LocalField v)} (hU : U ∈ 𝓝 x) :
    ∃ D S, x ∈ quarticChartBox v D S ∧ quarticChartBox v D S ⊆ U ∧
      QuarticLocalChartPiece v m G H D S ‖m.jac (x ∘ Sum.inr)‖ ∧ IsOpen (m.parameters '' S) := by
  obtain ⟨⟨f,hx,hf⟩,_⟩ := m.open_charts x G H hG hH
    (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)) hj
  let e := Homeomorph.sumPiEquivProdPi (Fin 3) (Fin 2) (fun _ => LocalField v)
  have nh : e.symm ⁻¹' (U ∩ f.source) ∈ 𝓝 (e x) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    rw [e.symm_apply_apply]
    exact inter_mem hU (f.open_source.mem_nhds hx)
  obtain ⟨D₀,hD₀,S₀,hS₀,hs⟩ := mem_nhds_prod_iff.mp nh
  have hn := norm_level_open
    (show Continuous (fun t : Fin 3 → LocalField v => t 0 - t 1*t 2) by fun_prop) one_ne_zero
  obtain ⟨D,hsD,hxD,hoD,hcD⟩ := localFieldVector_compact_open_nhds v
    (inter_mem hD₀ (hn.mem_nhds (show (e x).1 ∈ _ from hd)))
  obtain ⟨S,hsS,hxS,hoS,hcS,hjS,hiS,hpS⟩ := section_neighborhood m hj hS₀
  have hsub : quarticChartBox v D S ⊆ U ∩ f.source := by
    intro z hz
    have hz' : e.symm (e z) ∈ U ∩ f.source := hs (show e z ∈ D₀ ×ˢ S₀ from
      ⟨(hsD hz.1).1, hsS hz.2⟩)
    rwa [e.symm_apply_apply] at hz'
  refine ⟨D,S,⟨hxD,hxS⟩,hsub.trans inter_subset_left,⟨hG,hH,hoD,hcD,hoS,hcS,
    fun _ ht => (hsD ht).2,norm_pos_iff.mpr hj,hjS,hiS,?_⟩,hpS⟩
  rw [←hf]
  exact f.injOn.mono (hsub.trans inter_subset_right)

theorem shrink (h : QuarticLocalChartPiece v m G H D S d)
    {D' : Set (Fin 3 → LocalField v)} {S' : Set (Fin 2 → LocalField v)}
    (hD : D' ⊆ D) (oD : IsOpen D') (cD : IsCompact D')
    (hS : S' ⊆ S) (oS : IsOpen S') (cS : IsCompact S') :
    QuarticLocalChartPiece v m G H D' S' d :=
  ⟨h.detG,h.detH,oD,cD,oS,cS,fun _ ht => h.unitD _ (hD ht),h.pos,
    fun _ ht => h.jacS _ (hS ht),h.injS.mono hS,
    h.injChart.mono (show quarticChartBox v D' S' ⊆ quarticChartBox v D S from fun _ hx => ⟨hD hx.1,hS hx.2⟩)⟩

end QuarticLocalChartPiece
end SelmerRank

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

namespace QuarticLocalChartPiece
variable {v : FinitePrime K}
    {m : QuarticChartFamily (LocalField v)}
    {G H : Matrix (Fin 2) (Fin 2) (LocalField v)}
    {D : Set (Fin 3 → LocalField v)} {S : Set (Fin 2 → LocalField v)} {d : ℝ}

theorem model_eq (x : QuarticChartAxis → LocalField v) :
    BinaryQuartic.ofCoeffs (quarticChartCoeffs v (m.chart G H x)) =
      ((m.model x).transform G).transform (quarticChartGroupPart x * H) := by
  simp [quarticChartCoeffs, QuarticChartFamily.chart, quarticFullChartApply,
    Function.comp_assoc,BinaryQuartic.ofCoeffs_coeffs]

theorem parameter_open (h : QuarticLocalChartPiece v m G H D S d) :
    IsOpen (m.parameters '' S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨s,hs,rfl⟩
  have hj := norm_ne_zero_iff.mp ((h.jacS s hs).trans_ne h.pos.ne')
  obtain ⟨e,he,he'⟩ := QuarticChartFamily.open_chart_of_det (m.parameter_derivative s) hj
  rw [←he']
  exact ⟨e '' (S ∩ e.source),Set.image_mono inter_subset_left,
    e.isOpen_image_of_subset_source (h.openS.inter e.open_source) inter_subset_right,
    ⟨s,⟨hs,he⟩,rfl⟩⟩

theorem cut_parameters (h : QuarticLocalChartPiece v m G H D S d)
    {W : Set (Fin 2 → LocalField v)} (hw : W ⊆ m.parameters '' S)
    (ho : IsOpen W) (hc : IsCompact W) :
    ∃ S' ⊆ S, QuarticLocalChartPiece v m G H D S' d ∧ m.parameters '' S'=W := by
  refine ⟨S ∩ m.parameters ⁻¹' W, inter_subset_left,
    h.shrink Subset.rfl h.openD h.compactD inter_subset_left
      (h.openS.inter (ho.preimage (parameter_continuous m)))
      (h.compactS.inter_right (hc.isClosed.preimage (parameter_continuous m))), ?_⟩
  rw [Set.image_inter_preimage,Set.inter_eq_self_of_subset_right hw]

theorem weighted_map_of_model (h : QuarticLocalChartPiece v m G H D S d)
    (hI : IgusaLocalChangeOfVariablesInput K) (a : IntegralContent K) (w : ℝ)
    (hm : ∀ x∈quarticChartBox v D S,
      let f := ((m.model x).transform G).transform (quarticChartGroupPart x * H)
      f.IsLocalIntegral v ∧ quarticPlaceWeight v (contentAt a v) f=w) :
    Measure.map (quarticLocalVectorPair v)
      (((localVectorHaar v 5).restrict (quarticIntegralChartRegion v m G H D S)).withDensity
        (fun x => ENNReal.ofReal (quarticVectorPlaceWeight v a x))) =
      (ENNReal.ofReal w * ENNReal.ofReal ‖(3072:LocalField v)‖ * localFieldVectorHaar v 3 D) •
        (localFieldVectorHaar v 2).restrict (m.parameters '' S) := by
  apply h.weighted_map hI _ a w
  · intro y hy
    obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := hy
    change quarticPlaceWeight v (contentAt a v)
      (BinaryQuartic.ofCoeffs (fun i => (y i : LocalField v)))=w
    change quarticChartCoeffs v (m.chart G H x) = fun i => (y i : LocalField v) at hz
    rw [←hz,model_eq]
    exact (hm x hx).2
  · rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
    rw [model_eq]
    exact (hm x hx).1

end QuarticLocalChartPiece
end SelmerRank
