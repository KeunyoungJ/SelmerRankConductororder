import SelmerRank.CubicShellSupport
import SelmerRank.CubicArchFlex

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank.CubicPoint
open CubicSiegel QuarticPoint
variable {K : Type} [Field K] [NumberField K] {P D : Type}

theorem cubicShellWindow_invariants (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (p : ArchPair K) (s : ℝ) (hs : 0 < s) (g : CubicArchGroup K) (f : TernaryCubic K)
    (h : archEmbed f = archAct g (cubicShellSection p s)) :
    ∀ v : InfinitePlace K,
      algebraMap K v.Completion (ternaryCubicExplicitInvariantPair.evalA f.coordinates) =
        6^4 * archCompletionOfMixed v p.1 ∧
      algebraMap K v.Completion (ternaryCubicExplicitInvariantPair.evalB f.coordinates) =
        6^6 * archCompletionOfMixed v p.2 := by
  intro v
  have he := congrFun h v
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective (g v).unop
  rw [archAct,←show op (ProjGenLinGroup.mk G) = g v from unop_injective hG,act_mk] at he
  have hi := ternaryCubicTransform_invariants v₀ hInv (cubicShellSection p s v) _ G.det_ne_zero
  rw [←he,archEmbed,TernaryCubic.coordinates_ofCoordinates,
    ←ternaryCubicExplicitInvariantPair.evalA_map,←ternaryCubicExplicitInvariantPair.evalB_map] at hi
  exact ⟨hi.1.trans (cubicShellSection_invariants p s hs v).1,
    hi.2.trans (cubicShellSection_invariants p s hs v).2⟩

theorem cubicShellWindow_regular (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (p : ArchPair K) (hp : archRegular p) (s : ℝ) (hs : 0 < s)
    (g : CubicArchGroup K) (f : TernaryCubic K)
    (h : archEmbed f = archAct g (cubicShellSection p s)) :
    ternaryCubicDiscriminant f.coordinates ≠ 0 := by
  let v : InfinitePlace K := Classical.choice inferInstance
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  obtain ⟨ha,hb⟩ := cubicShellWindow_invariants v₀ hInv p s hs g f h v
  have hD : (archPairCurve p v).Δ ≠ 0 := by
    intro hz
    have he := archPairCurve_discriminant p v
    rw [hz,map_zero] at he
    exact (hp v).2.2.ne' (by rw [←archMixedLinear_norm,←he,norm_zero])
  intro hz
  have he := ternaryCubicExplicitInvariantPair.eval_formula f.coordinates
  rw [ternaryCubicDeltaStar_eval,hz,mul_zero] at he
  have hx := congrArg (algebraMap K v.Completion) he
  rw [map_zero,map_mul,map_neg,map_ofNat,map_add,map_mul,map_mul,map_ofNat,map_ofNat,map_pow,map_pow,ha,hb] at hx
  apply hD
  rw [WeierstrassCurve.Δ_of_isShortNF]
  change -16*(4*(archCompletionOfMixed v p.1)^3+27*(archCompletionOfMixed v p.2)^2) = 0
  linear_combination (-1/6^12 : v.Completion) * hx

theorem cubicShellWindow_pair (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (p : ArchPair K) (s : ℝ) (hs : 0 < s) (g : CubicArchGroup K) (f : TernaryCubic K)
    (h : archEmbed f = archAct g (cubicShellSection p s))
    (hd : ternaryCubicDiscriminant f.coordinates ≠ 0) :
    archPairOf (cubicNormalizedPair f hd) = p := by
  apply Prod.ext
  · apply archCompletionOfMixed_ext
    intro v
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
    rw [archPairOf,archCompletionOfMixed_rational]
    simp only [cubicNormalizedPair,map_div₀,map_pow,map_ofNat,(cubicShellWindow_invariants v₀ hInv p s hs g f h v).1]
    field_simp
  · apply archCompletionOfMixed_ext
    intro v
    let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
    rw [archPairOf,archCompletionOfMixed_rational]
    simp only [cubicNormalizedPair,map_div₀,map_pow,map_ofNat,(cubicShellWindow_invariants v₀ hInv p s hs g f h v).2]
    field_simp

variable [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]

theorem cubicShellTruncated_discrepancy_support (hBW : BarroeroWidmerProjectionInput)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ) (hc : 6 ≤ c)
    (q : CubicAdelicClass K) (b : BetaDomain (cubicAdelicNormalizedBeta q))
    (d δ : ℝ) (hd : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (hδ : 0 < δ) (hsmall : δ*(2*c*10+3:ℕ) < cubicLatticeSaving K/2)
    (Ω : (P × ArchPair K) × D → Prop) (hΩ : RealExpRegion _ Ω) :
    ∃ H C : ℝ, ∃ hH : 0 < H,
      (∀ Z : ℝ, 0 < Z → ∀ p, quarticShellSlice a Z p →
        ∀ v i, ‖(cubicShellSection p (cubicShellScale K Z) v).coordinates i‖ ≤ H*cubicShellScale K Z) ∧ 0 ≤ C ∧ ∀ (Z ρ : ℝ) (hZ : 1 ≤ Z), 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      ∀ (g : CubicArchGroup K) (hg : g ∈ b.body (cubicBodyCutoff K Z ρ)),
      ∀ (u : CubicBodyLabels K c → ℝ) (t : CubicBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      let F := cubicShellWindowGraph Ω d
      let t' := fun l => cubicShellParams a Z g (t l)
      let A := (cubicBetaBody_support_finite q b (cubicSmallWindow K d) (cubicSmallWindow_compact d hd)
        H hH Z ρ hZ g hg).toFinset
      |(∑ x ∈ A, cubicBodyTruncated a S c F u t' q (Z^δ) x) -
        cubicBodyCylinderMain a S c F u t' q (Z^δ)| ≤ C * Z^(5/6-cubicLatticeSaving K/2) := by
  obtain ⟨H,hH,hbox⟩ := cubicShellSection_box a
  obtain ⟨C,hC,h⟩ := cubicBetaBody_discrepancy hBW hInv a S c hc q b
    (cubicSmallWindow K d) (cubicSmallWindow_compact d hd) H δ hH hδ hsmall _
    (cubicShellWindowGraph_definable hΩ d)
  refine ⟨H,C,hH,hbox,hC,?_⟩
  intro Z ρ hZ hρ hρ' g hg u t hu
  have hz := zero_lt_one.trans_le hZ
  apply h Z ρ hZ hρ hρ' g hg u (fun l => cubicShellParams a Z g (t l)) hu
  · intro l y hy
    have hw : y ∈ cubicShellWindow Ω d a Z g (t l) := by
      rw [cubicShellWindow_eq]
      exact hy
    obtain ⟨p,hp,_,w,hw,he⟩ := hw
    exact ⟨w,hw,cubicShellSection p (cubicShellScale K Z),hbox Z hz p hp,he⟩
  · intro l f hf
    have hw : cubicMixedCoeffs f ∈ cubicShellWindow Ω d a Z g (t l) :=
      by
        rw [cubicShellWindow_eq]
        exact hf
    obtain ⟨p,hp,_,w,_,he⟩ := hw
    rw [cubicMixedArch_rational,←archAct_mul] at he
    obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
    exact cubicShellWindow_regular v₀ (hInv v₀) p hp.1.1 _ (cubicShellScale_pos Z hz) _ f he

theorem cubicShellTruncated_discrepancy (hBW : BarroeroWidmerProjectionInput)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ) (hc : 6 ≤ c)
    (q : CubicAdelicClass K) (b : BetaDomain (cubicAdelicNormalizedBeta q))
    (d δ : ℝ) (hd : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0)
    (hδ : 0 < δ) (hsmall : δ*(2*c*10+3:ℕ) < cubicLatticeSaving K/2)
    (Ω : (P × ArchPair K) × D → Prop) (hΩ : RealExpRegion _ Ω) :
    ∃ H C : ℝ, ∃ hH : 0 < H, 0 ≤ C ∧ ∀ (Z ρ : ℝ) (hZ : 1 ≤ Z), 0 ≤ ρ → 10*ρ ≤ cubicLatticeSaving K →
      ∀ (g : CubicArchGroup K) (hg : g ∈ b.body (cubicBodyCutoff K Z ρ)),
      ∀ (u : CubicBodyLabels K c → ℝ) (t : CubicBodyLabels K c → P), (∀ l, |u l| ≤ 1) →
      let F := cubicShellWindowGraph Ω d
      let t' := fun l => cubicShellParams a Z g (t l)
      let A := (cubicBetaBody_support_finite q b (cubicSmallWindow K d) (cubicSmallWindow_compact d hd)
        H hH Z ρ hZ g hg).toFinset
      |(∑ x ∈ A, cubicBodyTruncated a S c F u t' q (Z^δ) x) -
        cubicBodyCylinderMain a S c F u t' q (Z^δ)| ≤ C * Z^(5/6-cubicLatticeSaving K/2) := by
  obtain ⟨H,C,hH,_,hC,h⟩ := cubicShellTruncated_discrepancy_support hBW hInv a S c hc q b d δ hd
    hδ hsmall Ω hΩ
  exact ⟨H,C,hH,hC,h⟩

end SelmerRank.CubicPoint
