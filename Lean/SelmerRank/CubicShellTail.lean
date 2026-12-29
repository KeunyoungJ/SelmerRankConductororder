import SelmerRank.CubicRational
import SelmerRank.CubicShellApplication

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K] {P D : Type}

theorem cubicShellWindow_support (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (a : IntegralContent K) (Ω : (P × ArchPair K) × D → Prop)
    (d Z : ℝ) (hZ : 0 < Z) (g : CubicArchGroup K) (t : P) (f : TernaryCubic K)
    (hf : cubicMixedCoeffs f ∈ cubicShellWindow Ω d a Z g t) :
    ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0,
      let y := cubicNormalizedPair f hd
      quarticShellSlice a Z (archPairOf y) ∧
        (∃ z, Ω ((t,archPairOf y),z)) ∧
        ∃ w ∈ cubicSmallWindow K d,
          archEmbed f = g • (w • cubicShellSection (archPairOf y) (cubicShellScale K Z)) := by
  obtain ⟨p,hp,hcut,w,hw,he⟩ := hf
  rw [cubicMixedArch_rational,←archAct_mul] at he
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  have hd := cubicShellWindow_regular v₀ (hInv v₀) p hp.1.1 _ (cubicShellScale_pos Z hZ) _ f he
  have hy := cubicShellWindow_pair v₀ (hInv v₀) p _ (cubicShellScale_pos Z hZ) _ f he hd
  refine ⟨hd,?_⟩
  dsimp only
  rw [hy]
  exact ⟨hp,hcut,w,hw,by rw [he,archAct_mul]; rfl⟩

/-- Integrated full-to-truncated error on the actual shell, uniformly in the label tests. -/
theorem cubicShellTail_powerSaving
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hst : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K → Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (k : ℕ) (q : CubicAdelicClass K) (β : BetaDomain (cubicAdelicNormalizedBeta q))
    (Ω : (P × ArchPair K) × D → Prop)
    (d δ ρ : ℝ) (hd : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hρ : 0 < ρ) (hρ' : 20*ρ < δ/512/96) :
    ∃ M Z₀ : ℝ, 0 ≤ M ∧ 2 ≤ Z₀ ∧ ∀ Z ≥ Z₀,
      ∀ (u : CubicArchGroup K → CubicBodyLabels K k → ℝ)
        (t : CubicArchGroup K → CubicBodyLabels K k → P)
        (A : CubicArchGroup K → Finset (CubicBodyPoint q)),
      (∀ g l, |u g l| ≤ 1) →
      (∫⁻ g in β.body (cubicBodyCutoff K Z ρ), ∑ f ∈ A g,
          cubicBodyError a k (cubicShellWindowGraph Ω d) (u g)
            (fun l => cubicShellParams a Z g (t g l)) q S (Z^δ) f ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (M * Z^(5/6-δ/512/192)) := by
  obtain ⟨H,hH,hbox⟩ := cubicShellSection_box a
  obtain ⟨E,M',D',B,Z₀,_,hD,hB,hZ₀,htail⟩ :=
    cubicBodyTail_rational_bound a k (cubicShellWindowGraph Ω d) hInv hs hS hBW hA hC hst hP
      negative h β (cubicSmallWindow K d) (cubicSmallWindow_compact d hd)
      H δ (δ/512) ρ hH hδ' (by positivity) (by linarith) (by linarith) hρ hρ' (by linarith)
  obtain ⟨c,hc,hsup⟩ := cubicRationalFiber_sup hInv C hf (δ/16) (by positivity) B hB
  refine ⟨D'*(1+c),Z₀,by positivity,hZ₀,?_⟩
  intro Z hZ u t A hu
  have hz : 0 < Z := by linarith
  obtain ⟨p,_,hdisc,herr⟩ := htail Z hZ
  let r := fun y : Pair K => cubicShellSection (archPairOf y) (cubicShellScale K Z)
  refine (herr r A u (fun g l => cubicShellParams a Z g (t g l)) hu ?_).trans ?_
  · intro g _ x _ l z hx
    have hw : cubicMixedCoeffs x.val ∈ cubicShellWindow Ω d a Z g (t g l) := by
      rw [cubicShellWindow_eq]
      exact ⟨z,hx⟩
    obtain ⟨hD',hp,_,he⟩ := cubicShellWindow_support hInv a Ω d Z hz g (t g l) x.val hw
    exact ⟨hD',hp,hbox Z hz _ hp,he⟩
  · rw [mul_right_comm D' (1+c)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (hsup Z hz p hdisc E (Z^(δ/512)) (Z^(cubicBoxExponent K (2*ρ)))) 1)
      (by positivity)

end SelmerRank.CubicPoint
