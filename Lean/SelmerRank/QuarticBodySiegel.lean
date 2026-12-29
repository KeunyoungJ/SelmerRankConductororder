import SelmerRank.QuarticTwistedTail
import SelmerRank.QuarticBodyAverage

set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory Filter
open scoped Classical NumberField ENNReal Pointwise
namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

/-- The body error for the actual finite family. The bound is uniform in
precision, auxiliary real parameters, weight and admissible domains. -/
theorem quarticBodyPointError_average_powerSaving (Q : QuarticAdelicClass K) (A : IntegralContent K)
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ R : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8)
    (primes : QuarticRecordPrimeSet A := quarticDefaultRecordPrimeSet A) :
    ∃ m : ℕ, ∃ M Z₀ η : ℝ, 0 ≤ M ∧ 2 ≤ Z₀ ∧ 0 < η ∧ η < 5/6 ∧
      ∀ Z ≥ Z₀, ∀ (hZ : 0 < Z) (F : Set (QuarticArchGroup K)),
      IsFundamentalDomain (quarticBetaArchGroup Q) F (quarticArchHaarMeasure K) →
      ∀ (U : Set (QuarticArchGroup K)), MeasurableSet U → U ⊆ F →
      (∀ g ∈ U, quarticArchGrowth g R Z (ρ/2)) →
      ∀ {P D : Type} (c : ℕ) (Ω : (P × ArchPair K) × D → Prop)
        (u : QuarticBodyLabels K c → ℝ), (∀ l, |u l| ≤ 1) → ∀ t : QuarticBodyLabels K c → P,
      let μ := quarticArchHaarMeasure K
      (∫⁻ g in U, ∑ f ∈ quarticBodyPoints A Z hZ Q g, quarticBodyPointError A c Ω u t (Z^a) Q f primes
        ∂μ) ≤ ENNReal.ofReal (M * Z^(5/6-η)) *
          (μ F + ((m:ℝ≥0∞)*(24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))) * μ (quarticArchSmallWindow K)⁻¹) := by
  obtain ⟨B,_,hB⟩ := quarticShellWindow_box (P:=ℝ) (D:=ℝ) A R
  obtain ⟨m,M,Z₀,η,hM,hZ₀,hη,hη',hcount⟩ := quarticTwistedTail_powerSaving Q A
    hBW hA hC hS hP negative h C hf a b ρ B ha ha' hb hba hb' hρ hρ' hsave primes
  refine ⟨m,M,Z₀,η,hM,hZ₀,hη,hη',?_⟩
  intro Z hz hZ F hF U hU hUF hgrowth P D c Ω u hu t μ
  let T := fun g : QuarticArchGroup K => if g ∈ U then quarticBodyPoints A Z hZ Q g else ∅
  let Ψ := fun (_ : QuarticArchGroup K) (f : QuarticTwistedPoint Q) =>
    quarticBodyAux c Ω u t (quarticBodyPair f.val)
  have hT (g : QuarticArchGroup K) (f : QuarticTwistedPoint Q) (h : f ∈ T g) :
      g ∈ U ∧ ∃ σ b, quarticBodyLabel σ b A Z hZ g f.val := by
    by_cases hg : g ∈ U
    · exact ⟨hg,(quarticBodyPoints_mem A Z hZ Q g f).mp (by simpa only [T,ite_eq_left hg] using h)⟩
    simp [T,hg] at h
  have hwin (g : QuarticArchGroup K) (_hg : g ∈ F) (f : QuarticTwistedPoint Q) (h : f ∈ T g) :
      QuarticTailWindow A Z hZ g f.val := by
    obtain ⟨_,σ,b,hb⟩ := hT g f h
    exact quarticTailWindow_of_shell hb
  have hbox (g : QuarticArchGroup K) (_hg : g ∈ F) (f : QuarticTwistedPoint Q) (h : f ∈ T g) :
      ∀ i, ‖quarticMixedCoeffs f.val i‖ ≤ B * Z^(quarticBoxExponent K (ρ/2)) := by
    obtain ⟨hg,σ,b,hb⟩ := hT g f h
    exact hB (fun _ => True) σ b Z hZ g _ (hgrowth g hg) 0 _ hb
  let E := fun g : QuarticArchGroup K =>
    ∑ f ∈ quarticBodyPoints A Z hZ Q g, quarticBodyPointError A c Ω u t (Z^a) Q f primes
  have hi := setLIntegral_indicator (μ:=μ) (t:=F) hU E
  rw [Set.inter_eq_self_of_subset_left hUF] at hi
  rw [←hi]
  refine le_trans ?_ (hcount Z hz hZ F hF T Ψ (fun _ f => quarticBodyAux_abs c Ω u hu t
    (quarticBodyPair f.val)) hwin hbox)
  apply lintegral_mono
  intro g
  by_cases hg : g ∈ U
  · rw [Set.indicator_of_mem hg]
    simp only [E,T,ite_eq_left hg]
    apply Finset.sum_le_sum
    intro f hmem
    have hns := quarticBodyPoints_regular A Z hZ Q g f hmem
    rw [quarticTwistedWeightError_eq _ _ _ _ hns primes]
    exact le_rfl
  rw [Set.indicator_of_notMem hg]
  exact zero_le

end SelmerRank.QuarticPoint

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

/-- One domain and cutoff family control the full weighted body against the
literal cylinder main term, and the root-free complement against zero. -/
theorem quarticBodySiegel_discrepancy (Q : QuarticAdelicClass K) (A : IntegralContent K)
    (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8)
    {P D : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (c : ℕ) (hc : quarticBodyPrecision A ≤ c)
    (Ω : (P × ArchPair K) × D → Prop) (hΩ : RealExpRegion _ Ω)
    (hsmall : a*(2*c*5+3:ℕ) < quarticLatticeSaving K/2)
    (hbox : 5*(ρ/2) ≤ quarticLatticeSaving K)
    (primes : QuarticRecordPrimeSet A := quarticDefaultRecordPrimeSet A) :
    let μ := quarticArchHaarMeasure K
    ∃ F : Set (QuarticArchGroup K), MeasurableSet F ∧
      IsFundamentalDomain (quarticBetaArchGroup Q) F μ ∧ μ F ≠ ⊤ ∧
      ∃ U : ℝ → Set (QuarticArchGroup K), (∀ Z, MeasurableSet (U Z) ∧ U Z ⊆ F) ∧
      ∃ B M Z₀ η : ℝ, 1 ≤ B ∧ 0 ≤ M ∧ 2 ≤ Z₀ ∧ 0 < η ∧ η < 5/6 ∧
      ∀ Z ≥ Z₀, ∀ hZ : 0 < Z,
      (∀ g ∈ U Z, quarticArchGrowth g B Z (ρ/2)) ∧
      (∀ (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
        (∫⁻ g in U Z, ENNReal.ofReal |quarticBodySum A Z hZ Q g (fun x => quarticBodyFull A c Ω u t Q x primes) -
          quarticBodyCylinderMain A primes.val c Ω u t (Z^a) Z hZ Q g| ∂μ) ≤
            ENNReal.ofReal (M * Z^(5/6-η))) ∧
      (∀ w : QuarticArchGroup K → BinaryQuartic K → ℝ≥0∞,
        (∀ g ∈ F \ U Z, ∀ f, w g f ≠ 0 → w g f ≤ 1 ∧
          quarticAdelicIntegral (quarticAdelicNormalizedBeta Q • quarticAdelicModel f) ∧
          ¬f.projectiveRoots.Nonempty ∧ QuarticTailWindow A Z hZ g f) →
        (∫⁻ g in F \ U Z, ∑' f, w g f ∂μ) ≤ ENNReal.ofReal (M * Z^(5/6-quarticSiegelSaving K ρ))) ∧
      μ (F \ U Z) ≤ ENNReal.ofReal (M * Z^(-quarticSiegelSaving K ρ)) := by
  intro μ
  obtain ⟨F,hF,hfd,hfin,U₀,hU₀,hcut⟩ := quarticBetaArchGroup_truncation hO Q
  let U := fun Z => U₀ (quarticSiegelCutoff K Z ρ)
  have hU (Z) : MeasurableSet (U Z) ∧ U Z ⊆ F := hU₀ _
  refine ⟨F,hF,hfd,hfin,U,hU,?_⟩
  have hA' := zero_lt_one.trans_le (excessNorm_one_le A)
  obtain ⟨B,N,hB,hN,hbody⟩ := hcut (2*(excessNorm A)^12) (by positivity)
  obtain ⟨m,M,Z₀,η,hM,hZ₀,hη,hη',htail⟩ := quarticBodyPointError_average_powerSaving Q A
    hBW.basic hA hC hS hP negative h C hf a b ρ B ha ha' hb hba hb' hρ hρ' hsave primes
  let S := primes.val
  obtain ⟨E,hE,hdisc⟩ := quarticBodyTruncated_discrepancy A S c Ω hBW hc hΩ B a ha hsmall
  let V := μ F + ((m:ℝ≥0∞)*(24:ℝ≥0∞)^(Fintype.card (InfinitePlace K))) * μ (quarticArchSmallWindow K)⁻¹
  have hfin' : μ F ≠ ⊤ := hfin
  have hw : μ (quarticArchSmallWindow K)⁻¹ ≠ ⊤ := quarticArchSmallWindow_compact.inv.measure_ne_top
  have hv : V ≠ ⊤ := by unfold V; finiteness
  let M' := max N (M*V.toReal + E*(μ F).toReal)
  let e := min η (quarticLatticeSaving K/2)
  have he : 0 < e := lt_min hη (half_pos quarticLatticeSaving_pos)
  refine ⟨B,M',Z₀,e,hB,hN.trans (le_max_left _ _),hZ₀,he,(min_le_left _ _).trans_lt hη',?_⟩
  intro Z hz hZ
  have h1z : 1 ≤ Z := by linarith
  obtain ⟨hgr,_,hct,hvol⟩ := hbody Z ρ h1z hρ.le
  have hN' (z : ℝ) : ENNReal.ofReal (N * Z^z) ≤ ENNReal.ofReal (M' * Z^z) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨hgr,?_,?_,hvol.trans (hN' _)⟩
  · intro u t hu
    let W := fun g => quarticBodySum A Z hZ Q g (fun x => quarticBodyFull A c Ω u t Q x primes)
    let T := fun g => quarticBodySum A Z hZ Q g (quarticBodyTruncated A S c Ω u t (Z^a) Q)
    let L := fun g => quarticBodyCylinderMain A S c Ω u t (Z^a) Z hZ Q g
    let R := E * Z^(5/6-quarticLatticeSaving K/2)
    have hR : 0 ≤ R := by unfold R; positivity
    have hi : (∫⁻ g in U Z, ENNReal.ofReal |W g - L g| ∂μ) ≤
        ∫⁻ g in U Z, ENNReal.ofReal |W g - T g| + ENNReal.ofReal R ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=μ) (hU Z).1] with g hg
      have hd : |T g - L g| ≤ R := hdisc Q Z h1z g (ρ/2) (by positivity) hbox (hgr g hg) u t hu
      rw [←ENNReal.ofReal_add (abs_nonneg _) hR]
      exact ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans (add_le_add le_rfl hd))
    refine hi.trans ?_
    rw [lintegral_add_right _ measurable_const,setLIntegral_const]
    have ht0 := htail Z hz hZ F hfd (U Z) (hU Z).1 (hU Z).2 hgr c Ω u hu t
    have ht := le_trans (lintegral_mono (μ:=μ.restrict (U Z)) (show
        (fun g => ENNReal.ofReal |W g - T g|) ≤ (fun g =>
          ∑ f ∈ quarticBodyPoints A Z hZ Q g, quarticBodyPointError A c Ω u t (Z^a) Q f primes)
      from fun g => quarticBodyTruncated_error_majorant A c Ω u t (Z^a) Z hZ Q g primes)) ht0
    apply le_trans (add_le_add ht (mul_le_mul_right (measure_mono (μ:=μ) (hU Z).2) (ENNReal.ofReal R)))
    change ENNReal.ofReal (M * Z^(5/6-η)) * V + ENNReal.ofReal R * μ F ≤ _
    rw [←ENNReal.ofReal_toReal hv,←ENNReal.ofReal_toReal hfin',←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul hR,←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [add_mul]
    unfold R
    rw [mul_right_comm M, mul_right_comm E]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1z
      (sub_le_sub_left (min_le_left _ _) _)) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1z
        (sub_le_sub_left (min_le_right _ _) _)) (by positivity))
  · intro w hw'
    refine (hct w ?_).trans (hN' _)
    intro g hg f hf
    obtain ⟨hle,hi,hr,hh⟩ := hw' g hg f hf
    exact ⟨hle,hi,hr,hh.support⟩

end SelmerRank.QuarticPoint

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem quarticBodySiegel_exponents (K : Type) [Field K] [NumberField K] (c : ℕ) :
    ∃ a b ρ : ℝ, 0 < a ∧ a < 1/4 ∧ 0 < b ∧ b ≤ a/2 ∧ b < 1/18 ∧
      0 < ρ ∧ 5*ρ < b/48 ∧ b*(5+1/6) < (5/6:ℝ)*a/8 ∧
      a*(2*c*5+3:ℕ) < quarticLatticeSaving K/2 ∧ 5*(ρ/2) ≤ quarticLatticeSaving K := by
  let L := quarticLatticeSaving K
  let d := ((2*c*5+3:ℕ):ℝ)
  have hL : 0 < L := quarticLatticeSaving_pos
  have hd : 0 < d := by unfold d; positivity
  let a := min (1/8:ℝ) (L/(4*d))
  let b := a/100
  let ρ := min (b/1000) (L/10)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/8 := min_le_left _ _
  have hb : 0 < b := by unfold b; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ ≤ b/1000 := min_le_left _ _
  have hrl : ρ ≤ L/10 := min_le_right _ _
  have had : a*(4*d) ≤ L := (le_div_iff₀ (by positivity : 0 < 4*d)).mp (min_le_right _ _)
  refine ⟨a,b,ρ,ha,by linarith,hb,?_,?_,hr,by linarith,?_,?_,?_⟩
  · unfold b
    linarith
  · unfold b
    linarith
  · unfold b
    linarith
  · change a*d < L/2
    linarith
  · change 5*(ρ/2) ≤ L
    linarith

end SelmerRank.QuarticPoint

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

/-- Pointwise absolute bound by root-free points in the actual windows. -/
theorem quarticBodySigned_rootFree_bound (hC : LocalConductorInput K) (X : ℝ)
    (A : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (V : IsoClass K → ℝ) (hV : ∀ E, |V E| ≤ 1)
    (Q : QuarticAdelicClass K) :
    ∃ w : QuarticArchGroup K → BinaryQuartic K → ℝ≥0∞,
      (∀ g f, w g f ≠ 0 → w g f ≤ 1 ∧
        quarticAdelicIntegral (quarticAdelicNormalizedBeta Q • quarticAdelicModel f) ∧
        ¬f.projectiveRoots.Nonempty ∧ QuarticTailWindow A Z hZ g f) ∧
      ∀ g, ENNReal.ofReal |quarticBodySigned hC X A Z hZ V Q g| ≤ ∑' f, w g f := by
  let S (g : QuarticArchGroup K) := quarticBodyPoints A Z hZ Q g
  let T (g : QuarticArchGroup K) := (S g).filter fun x => ¬x.val.projectiveRoots.Nonempty
  let F (g : QuarticArchGroup K) := (T g).image Subtype.val
  let w (g : QuarticArchGroup K) (f : BinaryQuartic K) : ℝ≥0∞ := if f ∈ F g then 1 else 0
  refine ⟨w,?_,?_⟩
  · intro g f h
    have hm : f ∈ F g := by by_contra hn; exact h (ite_eq_right hn)
    refine ⟨(ite_eq_left hm).le,?_⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
    obtain ⟨σ,b,hw⟩ := (quarticBodyPoints_mem A Z hZ Q g x).mp hx
    exact ⟨x.property,hr,quarticTailWindow_of_shell hw⟩
  intro g
  have he : ∑' f, w g f = ((T g).card:ℝ≥0∞) := by
    rw [tsum_eq_sum (s:=F g) (fun _ hn => ite_eq_right hn)]
    calc
      _ = ∑ _ ∈ F g, (1:ℝ≥0∞) := Finset.sum_congr rfl (fun _ hf => ite_eq_left hf)
      _ = _ := by simp [F,Finset.card_image_of_injective _ Subtype.val_injective]
  rw [he,← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  unfold quarticBodySigned quarticBodySum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [show ((T g).card:ℝ) = ∑ _ ∈ T g, (1:ℝ) by simp]
  unfold T
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x hx
  have hn := quarticBodyPoints_regular A Z hZ Q g x hx
  have hf := quarticBodyVector_weight_mem Q x A hn
  have ha := quarticBodyArchWeight_mem A Z hZ g x.val
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hf.1,quarticBodyFactor,dite_eq_left hn]
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left h.2.2]
    exact (mul_le_of_le_one_left (mul_nonneg hf.1 (abs_nonneg _)) ha.2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hf.2).trans (hV _))
  · simp
    split <;> norm_num

end SelmerRank.QuarticPoint

namespace SelmerRank.QuarticPoint
open HomogeneousDiscriminant QuarticDescent
variable {K : Type} [Field K] [NumberField K]

/-- One domain and cutoff family control the actual signed tally, with the
body exception term separated and the cusp bounded absolutely. -/
theorem quarticBodySignedSiegel_discrepancy (Q : QuarticAdelicClass K) (A : IntegralContent K)
    (hO : QuarticOrrSiegelCoverInput K)
    (hBW : BarroeroWidmerProjectionInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b ρ : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0<b) (hba : b≤a/2) (hb' : b<1/18)
    (hρ : 0<ρ) (hρ' : 5*ρ<b/48)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8)
    {P D : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (c : ℕ) (hc : quarticBodyPrecision A ≤ c)
    (Ω : (P × ArchPair K) × D → Prop) (hΩ : RealExpRegion _ Ω)
    (hsmall : a*(2*c*5+3:ℕ) < quarticLatticeSaving K/2)
    (hbox : 5*(ρ/2) ≤ quarticLatticeSaving K)
    (primes : QuarticRecordPrimeSet A := quarticDefaultRecordPrimeSet A) :
    let μ := quarticArchHaarMeasure K
    ∃ F : Set (QuarticArchGroup K), MeasurableSet F ∧
      IsFundamentalDomain (quarticBetaArchGroup Q) F μ ∧ μ F ≠ ⊤ ∧
      ∃ U : ℝ → Set (QuarticArchGroup K), (∀ Z, MeasurableSet (U Z) ∧ U Z ⊆ F) ∧
      ∃ B M Z₀ η : ℝ, 1 ≤ B ∧ 0 ≤ M ∧ 2 ≤ Z₀ ∧ 0 < η ∧ η < 5/6 ∧
      ∀ Z ≥ Z₀, ∀ hZ : 0 < Z,
      (∀ g ∈ U Z, quarticArchGrowth g B Z (ρ/2)) ∧
      (∀ (X : ℝ) (V : IsoClass K → ℝ), (∀ E, |V E| ≤ 1) →
        (∫⁻ g in F \ U Z, ENNReal.ofReal |quarticBodySigned hC X A Z hZ V Q g| ∂μ) ≤
          ENNReal.ofReal (M * Z^(5/6-quarticSiegelSaving K ρ))) ∧
      μ (F \ U Z) ≤ ENNReal.ofReal (M * Z^(-quarticSiegelSaving K ρ)) ∧
      ∀ (u : QuarticBodyLabels K c → ℝ) (t : QuarticBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      ∀ (X : ℝ) (V : IsoClass K → ℝ), (∀ g ∈ U Z, quarticBodyTestMatches A c Ω u t hC X V Z hZ Q g primes) →
        (∫⁻ g in U Z, ENNReal.ofReal |quarticBodySigned hC X A Z hZ V Q g -
          quarticBodyCylinderMain A primes.val c Ω u t (Z^a) Z hZ Q g| ∂μ) ≤
          (∫⁻ g in U Z, ENNReal.ofReal (quarticBodyExceptionMass A Z hZ Q g) ∂μ) +
            ENNReal.ofReal (M * Z^(5/6-η)) := by
  intro μ
  obtain ⟨F,hF,hfd,hfin,U,hU,B,M,Z₀,η,hB,hM,hZ₀,hη,hη',hbody⟩ := quarticBodySiegel_discrepancy Q A
    hO hBW hA hC hS hP negative h C hf a b ρ ha ha' hb hba hb' hρ hρ' hsave c hc Ω hΩ hsmall hbox primes
  refine ⟨F,hF,hfd,hfin,U,hU,B,M,Z₀,η,hB,hM,hZ₀,hη,hη',?_⟩
  intro Z hzx hZ
  obtain ⟨hgrow,hm,hct,hvol⟩ := hbody Z hzx hZ
  refine ⟨hgrow,?_,hvol,?_⟩
  · intro X V hV
    obtain ⟨w,hw,hbound⟩ := quarticBodySigned_rootFree_bound hC X A Z hZ V hV Q
    exact (lintegral_mono hbound).trans (hct w (fun g _ => hw g))
  intro u t hu X V hm'
  refine le_trans ?_ (add_le_add (le_refl _) (hm u t hu))
  rw [←lintegral_add_left (quarticBodyExceptionMass_measurable A Z hZ Q)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=μ) (hU Z).1] with g hg
  apply (ENNReal.ofReal_le_ofReal (abs_sub_le _ (quarticBodySum A Z hZ Q g (fun x => quarticBodyFull A c Ω u t Q x primes)) _)).trans
  apply ENNReal.ofReal_add_le.trans
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (quarticBodySigned_exception A c Ω u t hC X V Z hZ Q g primes hu (hm' g hg))) le_rfl

end SelmerRank.QuarticPoint
