import SelmerRank.QuarticBodyRootSaving
import SelmerRank.QuarticBodyExceptionSaving
import SelmerRank.HigherRootPacking

/-! The exceptional contributions for the unit comparison at level two,
using the rational-root count in the coefficient box. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
open HigherRecord
variable {K : Type} [Field K] [NumberField K]

theorem quarticBodyRootMass_saving_direct
    (q : QuarticAdelicClass K) (R ρ : ℝ) (hR : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ C : ℝ, 0≤C ∧ ∀ (a : IntegralContent K) (Z : ℝ) (hZ : 1≤Z) (g : QuarticArchGroup K),
      (∀ x ∈ quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g,
        ∀ i,‖quarticMixedCoeffs x.val i‖≤R*Z^(quarticBoxExponent K ρ)) →
      quarticBodyRootMass a Z (zero_lt_one.trans_le hZ) q g≤C*Z^(5/6-1/48:ℝ) := by
  obtain ⟨C,hC,h⟩ := quarticRootExceptionBox_shell_direct q R ρ hR hρ hsmall
  refine ⟨C,hC,?_⟩
  intro a Z hZ g hbox
  let U := quarticBodyPoints a Z (zero_lt_one.trans_le hZ) q g
  let S := U.filter (fun x=>x.val.projectiveRoots.Nonempty)
  let T := quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))
  obtain ⟨hT,hb⟩ := h Z hZ
  let : Finite T := hT.to_subtype
  let enc (x : S) : T := ⟨x.val.val,
    quarticBodyPoint_mem_coefficientBox q x.val _ (hbox x.val (Finset.mem_filter.mp x.property).1),
    (Finset.mem_filter.mp x.property).2⟩
  have hi : Function.Injective enc := fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun y : T=>y.val) h))
  have hcard : (S.card:ℝ)≤Nat.card T := by
    have he := Nat.card_le_card_of_injective enc hi
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at he
    exact_mod_cast he
  calc
    _ ≤ ∑ _∈S,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      have hreg := quarticBodyPoints_regular a Z (zero_lt_one.trans_le hZ) q g x hx'
      have h₀ := quarticBodyArchWeight_mem a Z (zero_lt_one.trans_le hZ) g x.val
      have h₁ := quarticBodyVector_weight_mem q x a hreg
      exact (mul_le_mul h₀.2 h₁.2 h₁.1 zero_le_one).trans_eq (one_mul 1)
    _ = (S.card:ℝ) := by simp
    _ ≤ _ := hcard.trans hb

end SelmerRank.QuarticPoint

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open NumberField MeasureTheory Set
open scoped Classical NumberField ENNReal

namespace SelmerRank.QuarticPoint
open QuarticDescent
variable {K : Type} [Field K] [NumberField K]

theorem quarticBodyExceptionMass_integral_saving_direct (hC : LocalConductorInput K)
    (hHM : HasseMinkowskiTernaryInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hFfin : ∀ q, quarticArchHaarMeasure K (F q)≠⊤)
    (R ρ : ℝ) (hR' : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ D : ℝ, 0≤D ∧ ∀ (c : ClassGroup (𝓞 K)) (Z : ℝ) (hZ : 2≤Z)
      (G : QuarticAdelicClass K→Set (QuarticArchGroup K)), (∀ q,G q⊆F q) →
      (∀ q g, g∈G q → ∀ (hz : 0<Z), ∀ x∈quarticBodyPoints (chosenContent c) Z hz q g,
        ∀ i, ‖quarticMixedCoeffs x.val i‖≤R*Z^(quarticBoxExponent K ρ)) →
      (∑' q : QuarticAdelicClass K, ∫⁻ g in G q, ENNReal.ofReal
        (quarticBodyExceptionMass (chosenContent c) Z (by linarith) q g) ∂quarticArchHaarMeasure K) ≤
      ENNReal.ofReal (D*Z^(5/6-1/48:ℝ)) := by
  let : Finite (QuarticAdelicClass K) := quarticAdelicClass_finite
  let : Fintype (QuarticAdelicClass K) := Fintype.ofFinite _
  let H := quarticArchHaarMeasure K
  let W := H (quarticArchSmallWindow K)
  let e : ℝ := 5/6-1/48
  have hW := (quarticArchSmallWindow_haar (K:=K)).2
  choose M hM hr using fun q : QuarticAdelicClass K=>quarticBodyRootMass_saving_direct q R ρ hR' hρ hsmall
  obtain ⟨D,hD,ht⟩ := quarticBodyTorsionMass_integral_saving hC hHM hR hI C hf negative hCut
  refine ⟨(∑ q : QuarticAdelicClass K, M q*(H (F q)).toReal)+W.toReal*D,
    add_nonneg (Finset.sum_nonneg (fun q _=>mul_nonneg (hM q) ENNReal.toReal_nonneg))
      (mul_nonneg ENNReal.toReal_nonneg hD),?_⟩
  intro c Z hZ G hG hbox
  let a := chosenContent c
  let hz : 0<Z := zero_lt_one.trans_le (le_trans (by norm_num : (1:ℝ)≤2) hZ)
  have hz₁ : 1≤Z := le_trans (by norm_num) hZ
  let root (q : QuarticAdelicClass K) (g : QuarticArchGroup K) := ENNReal.ofReal (quarticBodyRootMass a Z hz q g)
  let tor (q : QuarticAdelicClass K) (g : QuarticArchGroup K) := ENNReal.ofReal (quarticBodyTorsionMass a Z hz q g)
  have hfinite := (actualUniformSelmer_bounds_of_local_inertia (actualConductorData hC) negative C hf
    (actualDivisionFiberCondition hC hR) (localInertiaCriterion_of_restriction hI)).1
  have htor (q : QuarticAdelicClass K) : Measurable (tor q) := by
    unfold tor
    simp_rw [quarticBodyTorsionMass_tally hC]
    apply quarticBodyTally_measurable
    · intro p _
      let : Finite (SelmerClasses (shortCurve (pairClass p).out) 2) :=
        hfinite 2 (by decide) (by decide) (pairClass p)
      exact (orbitCount_eq p hHM).1
    · exact fun p hp=>((quarticTorsionBodySample_mem hC a Z p).1 hp).2.1
  have hsplit (q : QuarticAdelicClass K) :
      (∫⁻ g in G q, ENNReal.ofReal (quarticBodyExceptionMass a Z hz q g) ∂H) ≤
        (∫⁻ g in G q,root q g ∂H)+(∫⁻ g in G q,tor q g ∂H) := by
    rw [←lintegral_add_right (root q) (htor q)]
    apply lintegral_mono
    intro g
    change ENNReal.ofReal (quarticBodyExceptionMass a Z hz q g)≤root q g+tor q g
    rw [quarticBodyExceptionMass_decompose]
    exact ENNReal.ofReal_add_le
  have hr' (q : QuarticAdelicClass K) :
      (∫⁻ g in G q,root q g ∂H)≤ENNReal.ofReal (M q*Z^e)*H (F q) := by
    have h := setLIntegral_mono (μ:=H) (s:=G q) (measurable_const (a:=ENNReal.ofReal (M q*Z^e)))
      (fun g hg=>ENNReal.ofReal_le_ofReal (hr q a Z hz₁ g (hbox q g hg hz)))
    rw [setLIntegral_const] at h
    exact h.trans (mul_le_mul' le_rfl (measure_mono (hG q)))
  have ht' (q : QuarticAdelicClass K) :
      (∫⁻ g in G q,tor q g ∂H)≤∫⁻ g in F q,tor q g ∂H := lintegral_mono_set (hG q)
  have hpow : Z^(7/12:ℝ)≤Z^e :=
    Real.rpow_le_rpow_of_exponent_le hz₁ (show (7/12:ℝ)≤e by dsimp [e]; norm_num)
  change (∑' q : QuarticAdelicClass K,∫⁻ g in G q,ENNReal.ofReal
    (quarticBodyExceptionMass a Z hz q g) ∂H)≤_
  calc
    _ ≤ ∑' q : QuarticAdelicClass K,((∫⁻ g in G q,root q g ∂H)+(∫⁻ g in G q,tor q g ∂H)) :=
      ENNReal.tsum_le_tsum hsplit
    _ ≤ (∑' q : QuarticAdelicClass K,ENNReal.ofReal (M q*Z^e)*H (F q))+
        (W*ENNReal.ofReal (D*Z^e)) := by
      rw [ENNReal.tsum_add]
      apply add_le_add (ENNReal.tsum_le_tsum hr')
      exact ((ENNReal.tsum_le_tsum ht').trans (ht c Z hZ F hF)).trans
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hD)))
    _ = _ := by
      have hq (q : QuarticAdelicClass K) : ENNReal.ofReal (M q*Z^e)*H (F q)=
          ENNReal.ofReal ((M q*(H (F q)).toReal)*Z^e) := by
        rw [mul_right_comm (M q),ENNReal.ofReal_mul (mul_nonneg (hM q) (by positivity)),
          ENNReal.ofReal_toReal (hFfin q)]
      have hw : W*ENNReal.ofReal (D*Z^e)=ENNReal.ofReal ((W.toReal*D)*Z^e) := by
        rw [mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hW]
      rw [tsum_fintype,hw]
      simp_rw [hq]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun q _=>by
          exact mul_nonneg (mul_nonneg (hM q) ENNReal.toReal_nonneg) (by positivity)),
        ←ENNReal.ofReal_add (Finset.sum_nonneg (fun q _=>
          mul_nonneg (mul_nonneg (hM q) ENNReal.toReal_nonneg) (by positivity)))
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hD) (by positivity)),
        add_mul,Finset.sum_mul]

theorem quarticBodyExceptionMass_growth_saving_direct (hC : LocalConductorInput K)
    (hHM : HasseMinkowskiTernaryInput K) (hR : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C)
    (negative : IsoClass K→Bool) (hCut : FiniteCutoffs ((actualConductorData hC).family negative))
    (F : QuarticAdelicClass K→Set (QuarticArchGroup K))
    (hF : ∀ q,IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K))
    (hFfin : ∀ q,quarticArchHaarMeasure K (F q)≠⊤)
    (c : ClassGroup (𝓞 K)) (B ρ : ℝ) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ D : ℝ, 0≤D ∧ ∀ (Z : ℝ) (hZ : 2≤Z)
      (G : QuarticAdelicClass K→Set (QuarticArchGroup K)), (∀ q,G q⊆F q) →
      (∀ q g, g∈G q → quarticArchGrowth g B Z ρ) →
      (∑' q : QuarticAdelicClass K,∫⁻ g in G q, ENNReal.ofReal
        (quarticBodyExceptionMass (chosenContent c) Z (by linarith) q g) ∂quarticArchHaarMeasure K) ≤
      ENNReal.ofReal (D*Z^(5/6-1/48:ℝ)) := by
  let a := chosenContent c
  obtain ⟨R,_,hr⟩ := quarticShellWindow_box (P:=ℝ) (D:=ℝ) a B
  obtain ⟨D,hD,hd⟩ := quarticBodyExceptionMass_integral_saving_direct hC hHM hR hI C hf negative hCut
    F hF hFfin (max 2 R) ρ (le_max_left _ _) hρ hsmall
  refine ⟨D,hD,?_⟩
  intro Z hZ G hG hg
  apply hd c Z hZ G hG
  intro q g hmem hz x hx i
  obtain ⟨σ,b,h⟩ := (quarticBodyPoints_mem ..).1 hx
  have he := hr (fun _=>True) σ b Z hz g ρ (hg q g hmem) 0 (quarticMixedCoeffs x.val) h i
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.le _))

end SelmerRank.QuarticPoint
