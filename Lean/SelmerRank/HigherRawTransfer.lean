import SelmerRank.HigherRawShell

/-! Restore the full archimedean volume, replace the continuous pair
volume by the actual pair count, and sum the one-sided shell errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherSiegel
open ContentShell QuarticComparison
variable {K : Type} [Field K] [NumberField K]

def UpperError (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ b D Z₀ : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ D ∧ 2 ≤ Z₀ ∧
    ∀ X Z : ℝ, 0 < X → Z₀ ≤ Z → f X Z ≤ D*Z^b

theorem split_upper (hC : LocalConductorInput K) (m : ℕ) (U : ℝ → IsoClass K → ℝ)
    (A R : ℝ → ℝ → ℝ)
    (ht : UpperError (fun X Z => (∑ c, contentShell hC m U c X Z) - A X Z))
    (hb : UpperError (fun X Z => A X Z - (m:ℝ)*R X Z))
    (hv : UniformShellSaving (fun X Z => (∑ c, pairSum hC U c X Z) - R X Z)) :
    OneSidedRank.RawUpper hC m U := by
  obtain ⟨a,E,Y,ha,ha',hE,hY,ht⟩ := ht
  obtain ⟨b,B,T,hb,hb',hB,hT,hbody⟩ := hb
  obtain ⟨c,D,L,hc,hc',hD,hL,hvol⟩ := hv
  let e := max a (max b c)
  let Z₀ := max Y (max T L)
  have hZ₀ : 2 ≤ Z₀ := hY.trans (le_max_left _ _)
  have h (Z : ℝ) (hZ : Z₀ ≤ Z) : 1 ≤ Z := by linarith
  refine raw_upper hC m U A (fun X Z => ∑ c, contentShell hC m U c X Z)
    (fun X Z => ∑ c, pairSum hC U c X Z) R m B D E e Z₀ (Nat.cast_nonneg _) hB hD hE
    (ha.trans_le (le_max_left _ _)) (max_lt ha' (max_lt hb' hc')) hZ₀
    (fun X Z _ hz => raw_eq hC m U X Z (by linarith [h Z hz])) ?_ ?_ ?_
  · intro X Z hx hz
    exact (hbody X Z hx ((le_max_left T L).trans ((le_max_right Y _).trans hz))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (h Z hz)
        ((le_max_left b c).trans (le_max_right a _))) hB)
  · intro X Z hx hz
    exact (ht X Z hx ((le_max_left Y _).trans hz)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (h Z hz) (le_max_left a _)) hE)
  · intro X Z hx hz
    exact (hvol X Z hx ((le_max_right T L).trans ((le_max_right Y _).trans hz))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (h Z hz)
        ((le_max_right b c).trans (le_max_right a _))) hD)

theorem pair_restore (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (L : ℝ → ℝ → ℝ) (hL : PairEstimate hC U L)
    (m α V b D : ℝ) (hm : 0 < m) (hV : α*V = m)
    (hb : 0 < b) (hb' : b < 5/6) (hD : 0 ≤ D)
    (R : ℝ → ℝ) (hR : ∀ M w Z : ℝ, 0 < Z → |w| ≤ M*Z^(5/6:ℝ) →
      |V*w - R Z*w| ≤ M*D*Z^b) :
    UniformShellSaving (fun X Z => (∑ c, pairSum hC U c X Z) -
      R Z * (α/m * ∑ _c : ClassGroup (𝓞 K), L X Z)) := by
  obtain ⟨M,hM,hl⟩ := hL.1
  let q := Fintype.card (ClassGroup (𝓞 K))
  have ht : UniformShellSaving (fun X Z => (∑ _c : ClassGroup (𝓞 K), L X Z) -
      R Z * (α/m * ∑ _c : ClassGroup (𝓞 K), L X Z)) := by
    refine ⟨b,|α/m| *(q*M)*D,2,hb,hb',by positivity,le_rfl,?_⟩
    intro X Z hx hz
    have hZ : 0 < Z := by linarith
    let w := ∑ _c : ClassGroup (𝓞 K), L X Z
    have hw : |α/m * w| ≤ |α/m| *(q*M)*Z^(5/6:ℝ) := by
      rw [abs_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      dsimp only [w]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl X Z hx hZ) (Nat.cast_nonneg _)
    have he : V*(α/m*w) = w := by
      rw [←mul_assoc,mul_div_assoc',mul_comm V α,hV,div_self hm.ne',one_mul]
    have hh := hR _ _ Z hZ hw
    rw [he] at hh
    exact hh
  have hs := UniformShellSaving.sum Finset.univ _ hL.2
  convert hs.add ht using 1
  funext X Z
  rw [Finset.sum_sub_distrib]
  ring

end SelmerRank.HigherSiegel
