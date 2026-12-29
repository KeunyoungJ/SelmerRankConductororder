import SelmerRank.UniformPairVolume
import SelmerRank.WeightedCellSample
import SelmerRank.OrbitShellReduction

/-! Uniform short-pair estimates, including the class multiplicity.
The volume in this file already contains the reciprocal covolume. -/

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Both constants are chosen before the two independent cutoffs. -/
def ShellApprox (A V : ℝ → ℝ → ℝ) : Prop :=
  ∃ b C : ℝ, 0 < b ∧ b < 5/6 ∧ 0 ≤ C ∧
    ∀ X Z : ℝ, 0 < X → 2 ≤ Z → |A X Z - V X Z| ≤ C*Z^b

def pairShellVolume (V : ℝ → ℝ → ℝ) (K : Type) [Field K] [NumberField K] (X Z : ℝ) : ℝ :=
  2*(NumberField.classNumber K:ℝ)/(Units.torsionOrder K:ℝ)*(V X (2*Z)-V X Z)

variable (hC : LocalConductorInput K) (negative : IsoClass K → Bool)
local notation "F₀" => WildExponents.family (actualConductorData hC) negative

set_option maxHeartbeats 1200000 in
/-- The same raw main term for every chosen content gives the class
shell main term. This applies also to an indicator depending on X. -/
theorem shellApprox_of_raw (h : FiniteCutoffs F₀) (U : ℝ → IsoClass K → ℝ)
    (V : ℝ → ℝ → ℝ) {b : ℝ} (hb : 0 < b) (hb' : b < 5/6)
    (hr : ∀ c : ClassGroup (𝓞 K), ∃ B : ℝ, 0 ≤ B ∧ ∀ X Z : ℝ, 0 < X → 1 ≤ Z →
      |(∑ p ∈ exactRawSample hC (chosenContent c) X Z, U X (pairClass p))-V X Z| ≤ B*Z^b) :
    ShellApprox (shellSum F₀ h U) (pairShellVolume V K) := by
  let w := (Units.torsionOrder K:ℝ)
  have hw : 0 < w := by dsimp [w,Units.torsionOrder]; exact_mod_cast Nat.card_pos (α:=Units.torsion K)
  choose B hB hcount using hr
  let B₀ := ∑ c, B c
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun c _ => hB c
  refine ⟨b,2/w*(B₀*(2^b+1)),hb,hb',by positivity,?_⟩
  intro X Z hX hZ
  let A := fun (c : ClassGroup (𝓞 K)) (t : ℝ) =>
    ∑ p ∈ exactRawSample hC (chosenContent c) X t, U X (pairClass p)
  let T := ∑ c, (A c (2*Z)-A c Z)
  have hsum : 2*T = w*shellSum F₀ h U X Z := by
    have hs := exactRawShell_weighted hC negative h X Z (by linarith) (U X)
    rw [Subsingleton.elim (Fintype.ofFinite (ClassGroup (𝓞 K)))
      (inferInstance : Fintype (ClassGroup (𝓞 K)))] at hs
    simpa only [shellSum, T, A, w] using hs
  have hmain : |T-(NumberField.classNumber K:ℝ)*(V X (2*Z)-V X Z)| ≤ B₀*(2^b+1)*Z^b := by
    have he : (NumberField.classNumber K:ℝ)*(V X (2*Z)-V X Z) =
        ∑ _ : ClassGroup (𝓞 K), (V X (2*Z)-V X Z) := by simp [NumberField.classNumber,mul_sub]
    unfold T B₀
    rw [he,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro c _
    rw [show A c (2*Z)-A c Z-(V X (2*Z)-V X Z) =
      (A c (2*Z)-V X (2*Z))-(A c Z-V X Z) by ring]
    refine (abs_sub _ _).trans ((add_le_add (hcount c X (2*Z) hX (by linarith))
      (hcount c X Z hX (by linarith))).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ Z)]
    ring
  have he : shellSum F₀ h U X Z - pairShellVolume V K X Z =
      (2/w)*(T-(NumberField.classNumber K:ℝ)*(V X (2*Z)-V X Z)) := by
    have hs : shellSum F₀ h U X Z = 2*T/w := (eq_div_iff hw.ne').mpr (by linarith)
    rw [hs]
    change 2*T/w - 2*(NumberField.classNumber K:ℝ)/w*(V X (2*Z)-V X Z) = _
    ring
  rw [he,abs_mul,abs_of_pos (div_pos (by norm_num) hw)]
  exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq (by ring)

theorem unitPairShell_approx (hBW : BarroeroWidmerInput)
    (hA : OpenAITheoremAForFixedExtension K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC) (h : FiniteCutoffs F₀) :
    ShellApprox (shellSum F₀ h (fun _ _ => 1)) (pairShellVolume (rawPairVolume hC) K) := by
  apply shellApprox_of_raw hC negative h _ _ (pairVolumeExponent_bounds (K:=K)).1
    (pairVolumeExponent_bounds (K:=K)).2
  intro c
  obtain ⟨B,hB,hcount⟩ := exactRawSample_uniform_volume hBW hA hC hS hP (chosenContent c)
  exact ⟨B,hB,fun X Z _ hZ => by simpa using hcount X Z hZ⟩

theorem ShellApprox.exactOrbit {F : Family K} {h : FiniteCutoffs F}
    {U : ℝ → IsoClass K → ℝ} {m : ℕ} {r : ℝ} {V : ℝ → ℝ → ℝ}
    (hp : ShellApprox (shellSum F h U) V)
    (ho : ShellApprox (shellSum F h (fun X E => U X E*classExactOrderCount m E))
      (fun X Z => r*V X Z)) :
    ExactOrbitShellCount F h m r U := by
  obtain ⟨b,B,hb,hb',hB,hp⟩ := hp
  obtain ⟨d,D,hd,hd',hD,ho⟩ := ho
  refine ⟨max b d,B,D,V,hb.trans_le (le_max_left _ _),max_lt hb' hd',hB,hD,?_,?_⟩
  · intro X Z hX hZ
    exact (hp X Z hX hZ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) hB)
  · intro X Z hX hZ
    exact (ho X Z hX hZ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)) hD)

end SelmerRank
