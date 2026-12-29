import SelmerRank.QuarticCellHaarMain
import SelmerRank.QuarticCellVolumeBounds

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticComparison
open QuarticPoint QuarticDescent
variable {K : Type} [Field K] [NumberField K]
variable {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ)

def quarticCellIntegral (A : IntegralContent K)
    (q : QuarticAdelicClass K) (F : Set (QuarticArchGroup K)) (X Z : ℝ) : ℝ :=
  if hZ : 0<Z then ∫ g in F, quarticBodySigned hC X A Z hZ (fun E => ind (actualCellInside R H Γ i X E)) q g ∂quarticArchHaarMeasure K
  else 0

theorem quarticCellIntegral_saving (hR : LocalRootStability R)
    (hi : twistSpecialPrimes H Γ ⊆ i.1.1) (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hP : PotentiallyMultiplicativeInput hC) (hCut : FiniteCutoffs (rootFamily R))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (hHM : HasseMinkowskiTernaryInput K)
    (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hCohen : CohenQuarticSpecializationInput)
    (hIgusa : IgusaLocalChangeOfVariablesInput K) (hM : MattuckInput K)
    (cl : ClassGroup (𝓞 K)) :
    let μ := quarticArchHaarMeasure K
    let A := chosenContent cl
    ∃ F : QuarticAdelicClass K → Set (QuarticArchGroup K),
      (∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) μ) ∧
      ∀ q, UniformShellSaving (fun X Z=>quarticCellIntegral R H Γ i A q (F q) X Z -
        μ.real (F q) * quarticRawCellMain R H Γ i X Z) := by
  intro μ A
  let negative := rootNegative R
  let hS := localRootStability_conductor R hR
  let primes := quarticCellPrimeSet H Γ i A
  obtain ⟨c,n,hc,hprec,hcong⟩ := quarticCellLabels_precision R H Γ i A hR hP hi
  obtain ⟨a,b,ρ,ha,ha',hb,hba,hb',hρ,hρ',hsave,hsmall,hbox⟩ :=
    quarticBodySiegel_exponents K c
  have hSiegel (q : QuarticAdelicClass K) := quarticBodySignedSiegel_discrepancy q A hO hBW
    hA hC hS hP negative hCut C hf a b ρ ha ha' hb hba hb' hρ hρ' hsave
    c hc (quarticCellCutGraph H Γ i) (quarticCellCutGraph_definable H Γ i) hsmall hbox primes
  choose F _ hF hFfin hU' using hSiegel
  refine ⟨F,hF,?_⟩
  intro q
  obtain ⟨U,hU,B,M,Z₀,η,_,hM₀,hZ₀,hη,_,hbody⟩ := hU' q
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_one hC hHM hred hI C hf negative hCut hCohen
    F hF hFfin cl B (ρ/2) (by positivity) (by linarith) q
  obtain ⟨W,hW,hw⟩ := cellShellVolume_abs_le R H Γ i hR
  have hscale : 0<quarticBodyPairScale K := quarticBodyPairScale_pos
  let L := bodyArchScale K * bodyShellBound A 1 * bodyRecordPenalty A 1 primes
  have hH : 0 ≤ L :=
    mul_nonneg (mul_pos bodyArchScale_pos (bodyShellBound_pos A 1 zero_lt_one)).le
      (bodyRecordPenalty_nonneg A 1 zero_lt_one primes)
  obtain ⟨d,E,hd₀,hd₁,hE,he⟩ := shellError_power (μ.real (F q)) D L M
    (quarticBodyPairScale K*W) η a (quarticSiegelSaving K ρ) ENNReal.toReal_nonneg hD hH hM₀
    (mul_nonneg hscale.le hW) hη ha (quarticSiegelSaving_pos hρ)
  refine ⟨d,E,Z₀,hd₀,hd₁,hE,hZ₀,?_⟩
  intro X Z hX hz
  have h2 := hZ₀.trans hz
  have hZ : 0<Z := by linarith
  obtain ⟨hg,ht,hvol,hbdy⟩ := hbody Z hz hZ
  let V := fun X E => ind (actualCellInside R H Γ i X E)
  have hV (E : IsoClass K) : |V X E| ≤ 1 := by
    unfold V ind
    split <;> norm_num
  have hmatch := quarticBodyTestMatches_cell R H Γ i A c n hprec hcong hi X Z hX hZ q
  have hbody' := hbdy (quarticCellWeight R H Γ i A c) (fun _ => quarticCellParameter H Γ i A X)
    (quarticCellWeight_abs R H Γ i A c) X (V X) (fun g _ => hmatch g)
  have hexc := hd Z h2 (U Z) (hU Z).2 hg
  have hfin := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
      (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1
  have hint := (arithmeticOrbitShell_signed hC X Z hZ F hF hHM
    (hfin 2 (by decide) (by decide)) V cl).1 q
  have hmain : |quarticRawCellMain R H Γ i X Z| ≤ quarticBodyPairScale K*W*Z^(5/6:ℝ) := by
    rw [quarticRawCellMain,abs_mul,abs_of_pos hscale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw X Z hX hZ) hscale.le
  dsimp only [quarticCellIntegral]
  rw [dite_eq_left hZ]
  refine le_trans ?_ (he Z (by linarith) _ hmain)
  refine integratedShellError μ (F q) (U Z) (hU Z).1 (hU Z).2 (hFfin q)
    (quarticBodySigned hC X A Z hZ (V X) q)
    (quarticBodyCylinderMain A primes.val c (quarticCellCutGraph H Γ i) (quarticCellWeight R H Γ i A c)
      (fun _ => quarticCellParameter H Γ i A X) (Z^a) Z hZ q)
    _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    hint ?_ (fun g _=>quarticCellCylinder_raw R H Γ i hR A c n hprec hcong hi hIgusa hM hc X Z a hX hZ q g)
      (ht X (V X) hV) hvol
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hbody'.trans (add_le_add hexc le_rfl)


end SelmerRank.QuarticComparison
