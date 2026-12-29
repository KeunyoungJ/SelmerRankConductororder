import SelmerRank.CellPairVolume

set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter
open scoped NumberField Classical Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def PairVolumeHomogeneous (V : ℝ → ℝ → ℝ) : Prop :=
  ∀ X Z t : ℝ, 0 < t → V (t*X) (t*Z) = t^(5/6:ℝ)*V X Z

theorem PairVolumeHomogeneous.shell (V : ℝ → ℝ → ℝ) (hV : PairVolumeHomogeneous V) :
    PairVolumeHomogeneous (pairShellVolume V K) := by
  intro X Z t ht
  unfold pairShellVolume
  rw [show 2*(t*Z) = t*(2*Z) by ring,hV X (2*Z) t ht,hV X Z t ht]
  ring

theorem cellPairVolume_homogeneous {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (Γ : FiniteTwistGroup K) (i : CellIndex H Γ) :
    PairVolumeHomogeneous (cellPairVolume R H Γ i) := by
  intro X Z t ht
  unfold cellPairVolume
  dsimp only
  split_ifs
  · let e := cellRadialEndpoints H Γ i
    change cellUnweightedMass R H Γ i *
      (volume.real (archSignedCut (t*Z) (e.2*(t*X*recordQuotientNorm i.1)) i.2.2.1) -
       volume.real (archSignedCut (t*Z) (e.1*(t*X*recordQuotientNorm i.1)) i.2.2.1))/baseCovolume K =
      _
    rw [show e.2*(t*X*recordQuotientNorm i.1) = t*(e.2*(X*recordQuotientNorm i.1)) by ring,
      show e.1*(t*X*recordQuotientNorm i.1) = t*(e.1*(X*recordQuotientNorm i.1)) by ring,
      Measure.real_def,archSignedCut_scale _ _ t ht,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
      Measure.real_def,archSignedCut_scale _ _ t ht,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
    simp only [Measure.real_def,e]
    ring
  · simp

theorem ShellApprox.unique_volume {A V W : ℝ → ℝ → ℝ} (hV : PairVolumeHomogeneous V)
    (hW : PairVolumeHomogeneous W) (hA : ShellApprox A V) (hB : ShellApprox A W)
    (X Z : ℝ) (hX : 0 < X) (hZ : 0 < Z) : V X Z = W X Z := by
  obtain ⟨b,C,hb,hb',hC,hA⟩ := hA
  obtain ⟨d,D,hd,hd',hD,hB⟩ := hB
  have hlim : Tendsto (fun t : ℝ => C*Z^b*t^(b-5/6)+D*Z^d*t^(d-5/6)) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_neg_atTop (sub_pos.mpr hb')).const_mul (C*Z^b)
    have h₂ := (tendsto_rpow_neg_atTop (sub_pos.mpr hd')).const_mul (D*Z^d)
    simpa [neg_sub] using h₁.add h₂
  have hbound : ∀ᶠ t : ℝ in atTop,
      |V X Z-W X Z| ≤ C*Z^b*t^(b-5/6)+D*Z^d*t^(d-5/6) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2/Z)] with t ht ht'
    have htZ : 2 ≤ t*Z := (div_le_iff₀ hZ).mp ht'
    have he : |(V (t*X) (t*Z)-A (t*X) (t*Z))-(W (t*X) (t*Z)-A (t*X) (t*Z))| ≤
        C*(t*Z)^b+D*(t*Z)^d := by
      apply (abs_sub _ _).trans
      rw [abs_sub_comm (V _ _) _, abs_sub_comm (W _ _) _]
      exact add_le_add (hA _ _ (mul_pos ht hX) htZ) (hB _ _ (mul_pos ht hX) htZ)

    rw [show (V (t*X) (t*Z)-A (t*X) (t*Z))-(W (t*X) (t*Z)-A (t*X) (t*Z)) =
      V (t*X) (t*Z)-W (t*X) (t*Z) by ring,hV X Z t ht,hW X Z t ht,← mul_sub,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht _)] at he
    apply ((le_div_iff₀' (Real.rpow_pos_of_pos ht (5/6:ℝ))).mpr he).trans_eq
    rw [add_div,Real.mul_rpow ht.le hZ.le,Real.mul_rpow ht.le hZ.le,
        show C*(t^b*Z^b)/t^(5/6:ℝ) = C*Z^b*(t^b/t^(5/6:ℝ)) by ring,
        show D*(t^d*Z^d)/t^(5/6:ℝ) = D*Z^d*(t^d/t^(5/6:ℝ)) by ring,
        ← Real.rpow_sub ht,← Real.rpow_sub ht]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hbound) (abs_nonneg _)))

end SelmerRank
