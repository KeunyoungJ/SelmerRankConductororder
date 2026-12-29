import SelmerRank.CubicCuspComparison
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MulAction MeasureTheory
open scoped Classical MatrixGroups NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel
variable {K : Type} [Field K] [NumberField K]

variable (a : IntegralContent K) (Z d : ℝ) (q : CubicAdelicClass K)

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
def cubicNonsectionTally (g : CubicArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ) :=
  ∑' x : CubicBodyPoint q, if x.val.SectionEquivalent then 0 else cubicBodyTerm a Z d q g T U x

def cubicNonsectionSigned (T : Finset (Pair K)) (U : Pair K → ℝ) (g : CubicArchGroup K) :=
  (cubicNonsectionTally a Z d q g T U).toReal - (cubicNonsectionTally a Z d q g T (-U)).toReal

include hInv hs in
theorem cubicNonsectionTally_eq (g : CubicArchGroup K) (T : Finset (Pair K)) (U : Pair K → ℝ)
    (ht : ∀ p ∈ T, quarticShellSlice a Z (archPairOf p)) :
    cubicNonsectionTally a Z d q g T U =
      ∑' p : T, ENNReal.ofReal (U p.val) *
        ∑' o : CubicSolubleOrbits p.val, if o.out.val.SectionEquivalent then 0 else cubicBodyOrbitTally a Z d q g o := by
  let W := fun x : CubicBodyPoint q => if x.val.SectionEquivalent then 0 else cubicBodyTerm a Z d q g T U x
  have hw : Function.support W ⊆ Set.range (cubicBodyPointOf T q) := by
    intro x hx
    refine cubicBodyTerm_support a Z d q hInv hs g T U ?_
    change W x ≠ 0 at hx
    unfold W at hx
    split at hx
    · contradiction
    · exact hx
  change ∑' x, W x = _
  rw [←(cubicBodyPointOf_injective hInv T q).tsum_eq hw,
    ENNReal.tsum_sigma (fun p i => W (cubicBodyPointOf T q ⟨p,i⟩))]
  apply tsum_congr
  intro p
  rw [ENNReal.tsum_sigma (fun o x => W (cubicBodyPointOf T q ⟨p,o,x⟩)), ←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro o
  have he (x : CubicBetaIntegralPoint q o.out.val) : x.val.SectionEquivalent ↔ o.out.val.SectionEquivalent := by
    obtain ⟨b,hb⟩ := x.property.1
    change b • o.out.val = x.val at hb
    obtain ⟨G,hG⟩ := Matrix.ProjGenLinGroup.mk_surjective b.unop
    rw [←hb,←show MulOpposite.op (Matrix.ProjGenLinGroup.mk G) = b from MulOpposite.unop_injective hG,
      cubicProjective_smul_mk]
    exact TernaryCubic.sectionEquivalent_transform_iff _ _
  by_cases h : o.out.val.SectionEquivalent
  · rw [ite_eq_left h, mul_zero]
    have hz (x : CubicBetaIntegralPoint q o.out.val) : W (cubicBodyPointOf T q ⟨p,o,x⟩) = 0 :=
      ite_eq_left ((he x).mpr h)
    simp_rw [hz,tsum_zero]
  rw [ite_eq_right h]
  rw [cubicBodyOrbitTally,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  obtain ⟨hd,hp,_⟩ := cubicSolubleOrbit_invariants hInv o.out x.val x.property.1
  unfold W cubicBodyTerm cubicBodyPointOf
  dsimp only
  rw [ite_eq_right (mt (he x).mp h), cubicBodyGate,dite_eq_left hd,hp,ite_eq_left p.property,
    cubicBodyArchWeight,dite_eq_left hd,hp,ite_eq_left (ht p.val p.property)]


variable (hZ : 0 < Z) (T : Finset (Pair K)) (U : Pair K → ℝ) (hU : ∀ p, |U p| ≤ 1)

include hInv hZ hU in
theorem cubicNonsectionSigned_nonsection (g : CubicArchGroup K) :
    ∃ w : TernaryCubic K → ℝ≥0∞,
      (∀ f, w f ≠ 0 → w f ≤ 1 ∧ BetaIntegral (cubicAdelicNormalizedBeta q) f ∧
        ternaryCubicDiscriminant f.coordinates ≠ 0 ∧ ¬f.SectionEquivalent ∧
        cubicBodyArchWeight a Z d g f ≠ 0) ∧
      ENNReal.ofReal |cubicNonsectionSigned a Z d q T U g| ≤ ∑' f, w f := by
  let w := fun f : TernaryCubic K =>
    if BetaIntegral (cubicAdelicNormalizedBeta q) f ∧ ¬f.SectionEquivalent ∧
      cubicBodyArchWeight a Z d g f ≠ 0 then (1:ℝ≥0∞) else 0
  refine ⟨w,?_,?_⟩
  · intro f hf
    unfold w at hf
    split at hf
    · rename_i h
      exact ⟨(ite_eq_left h).le,h.1,(cubicBodyArchWeight_support a Z d g f h.2.2).choose,h.2⟩
    · contradiction
  have hp (x : CubicBodyPoint q) :
      (if x.val.SectionEquivalent then 0 else cubicBodyTerm a Z d q g T U x) +
        (if x.val.SectionEquivalent then 0 else cubicBodyTerm a Z d q g T (-U) x) ≤ w x.val := by
    by_cases h : x.val.SectionEquivalent
    · simp [h]
    rw [ite_eq_right h, ite_eq_right h]
    have hg : |cubicBodyGate T U x.val| ≤ 1 := by
      unfold cubicBodyGate
      split_ifs <;> simp [hU]
    have he : cubicBodyGate T (-U) x.val = -cubicBodyGate T U x.val := by
      unfold cubicBodyGate
      split_ifs <;> simp
    have hab : ∀ z : ℝ, ENNReal.ofReal z + ENNReal.ofReal (-z) = ENNReal.ofReal |z| := by
      intro z
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hz),add_zero]
      · rw [abs_of_nonpos hz,ENNReal.ofReal_of_nonpos hz,zero_add]
    rw [cubicBodyTerm,cubicBodyTerm,he,←add_mul,hab]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hg) le_rfl).trans ?_
    rw [ENNReal.ofReal_one,one_mul]
    by_cases hr : cubicBodyArchWeight a Z d g x.val = 0
    · rw [hr,mul_zero]
      exact zero_le
    have hw : w x.val = 1 := ite_eq_left ⟨x.property,h,hr⟩
    rw [hw]
    obtain ⟨hn,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val hr
    let s := cubicShellSection (archPairOf (cubicNormalizedPair x.val hn)) (cubicShellScale K Z)
    obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
    obtain ⟨b,hb⟩ := cubicShellSection_equivalent v₀ (hInv v₀) x.val hn _ (cubicShellScale_pos (K:=K) Z hZ)
    let : Finite (MulAction.stabilizer (CubicArchGroup K) s) :=
      ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec x.val hn s b hb).1
    rw [cubicBodyArchWeight,dite_eq_left hn,ite_eq_left hp]
    have hfin := ENNReal.ofReal_le_ofReal (cubicFullVectorWeight_mem a (cubicBodyVector q x)).2
    rw [ENNReal.ofReal_one] at hfin
    exact (mul_le_mul' hfin (cubicArchWindowWeight_le_one s _ g _)).trans (by simp)
  have habs (x y : ℝ≥0∞) : ENNReal.ofReal |x.toReal-y.toReal| ≤ x+y := by
    refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
    rw [abs_of_nonneg ENNReal.toReal_nonneg,abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
  refine (habs _ _).trans ?_
  rw [cubicNonsectionTally,cubicNonsectionTally,←ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum hp).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [←Finset.sum_image (f:=w) Subtype.val_injective.injOn]
  exact ENNReal.sum_le_tsum _

include hInv in
theorem cubicNonsectionSigned_cusp (β : BetaDomain (cubicAdelicNormalizedBeta q))
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z > (0:ℝ), ∀ (T : Finset (Pair K)) (U : Pair K → ℝ),
      (∀ p, |U p| ≤ 1) → ∀ L > (0:ℝ),
      let G := β.F \ β.body L
      (∫⁻ g in G, ENNReal.ofReal |cubicNonsectionSigned a Z d q T U g| ∂cubicArchHaarMeasure K) ≤
          ENNReal.ofReal (C*Z^(5/6:ℝ)*L⁻¹) := by
  obtain ⟨H,hH,hbox⟩ := cubicShellSection_box a
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨C,hC,h⟩ := β.tail_weighted v₀ (hInv v₀) (cubicSmallWindow K d)
    (cubicSmallWindow_compact d hdet) H hH
  refine ⟨C,hC,?_⟩
  intro Z hZ T U hU L hL G
  choose w hw hbound using fun g => cubicNonsectionSigned_nonsection a Z d q hInv hZ T U hU g
  refine (lintegral_mono hbound).trans ?_
  refine h Z L hZ hL w ?_
  intro g _ f hf
  obtain ⟨hle,hi,hD,hn,ha⟩ := hw g f hf
  obtain ⟨hd,hp,b,hb,he⟩ := cubicBodyArchWeight_support a Z d g f ha
  exact ⟨hle,⟨b,hb,_,hbox Z hZ _ hp,he⟩,hi,hD,hn⟩

end SelmerRank.CubicPoint
