import SelmerRank.CubicShellSigned
import SelmerRank.CubicShellDiscrepancy

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]
variable (a : IntegralContent K) (Z d : ℝ)
    (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hZ : 0 < Z)
    (T : Finset (Pair K)) (U : Pair K → ℝ) (q : CubicAdelicClass K)
    (g : CubicArchGroup K)

theorem cubicFullVectorWeight_mem (x : AdelicVectors K 10) :
    cubicFullVectorWeight a x ∈ Set.Icc (0:ℝ) 1 := by
  unfold cubicFullVectorWeight
  by_cases hf : (Function.mulSupport (cubicRecordPlaceWeight a x)).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset _ (show Function.mulSupport _ ⊆ (hf.toFinset : Set _) from
      fun v hv => (Set.Finite.mem_toFinset hf).mpr hv)]
    exact ⟨Finset.prod_nonneg fun v _ => (cubicVectorPlaceWeight_mem_Icc v a (x v)).1,
      (Finset.prod_le_prod₀ (s:=hf.toFinset) (g:=fun _ => (1:ℝ))
        (fun v _ => (cubicVectorPlaceWeight_mem_Icc v a (x v)).1)
        (fun v _ => (cubicVectorPlaceWeight_mem_Icc v a (x v)).2)).trans_eq Finset.prod_const_one⟩
  · rw [finprod_of_infinite_mulSupport hf]
    exact ⟨zero_le_one,le_rfl⟩

theorem cubicBodyArchWeight_support (f : TernaryCubic K) (h : cubicBodyArchWeight a Z d g f ≠ 0) :
    ∃ hd : ternaryCubicDiscriminant f.coordinates ≠ 0,
      quarticShellSlice a Z (archPairOf (cubicNormalizedPair f hd)) ∧
      ∃ w ∈ cubicSmallWindow K d,
        archEmbed f = g • (w • cubicShellSection (archPairOf (cubicNormalizedPair f hd)) (cubicShellScale K Z)) := by
  unfold cubicBodyArchWeight at h
  split at h
  · rename_i hd
    dsimp only at h
    split at h
    · rename_i hp
      let p := archPairOf (cubicNormalizedPair f hd)
      let r := cubicShellSection p (cubicShellScale K Z)
      let E := {w : CubicArchGroup K // w ∈ cubicSmallWindow K d ∧ archEmbed f = g • (w • r)}
      have hE : Nonempty E := by
        by_contra hn
        let : IsEmpty E := not_nonempty_iff.mp hn
        apply h
        change _ * (Nat.card E:ℝ≥0∞) = 0
        simp
      exact ⟨hd,hp,hE.some.val,hE.some.property⟩
    · contradiction
  · contradiction

def cubicSignedPoint (x : CubicBodyPoint q) : ℝ :=
  cubicBodyGate T U x.val * (cubicFullVectorWeight a (cubicBodyVector q x) *
    (cubicBodyArchWeight a Z d g x.val).toReal)

theorem cubicBodyTerm_real (x : CubicBodyPoint q) :
    (cubicBodyTerm a Z d q g T U x).toReal - (cubicBodyTerm a Z d q g T (-U) x).toReal =
      cubicSignedPoint a Z d T U q g x := by
  have he : cubicBodyGate T (-U) x.val = -cubicBodyGate T U x.val := by
    unfold cubicBodyGate
    split_ifs <;> simp
  simp only [cubicBodyTerm,he,ENNReal.toReal_mul]
  rw [
    ENNReal.toReal_ofReal (cubicFullVectorWeight_mem a _).1,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal',
    ←sub_mul,cubicSignedPoint]
  rcases le_total 0 (cubicBodyGate T U x.val) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

include hInv hZ in
theorem cubicShellSigned_eq_sum (A : Finset (CubicBodyPoint q))
    (hA : ∀ x : CubicBodyPoint q, cubicBodyArchWeight a Z d g x.val ≠ 0 → x ∈ A) :
    cubicShellSigned a Z d T U q g = ∑ x ∈ A, cubicSignedPoint a Z d T U q g x := by
  have he (V : Pair K → ℝ) :
      (cubicBodyTally a Z d q g T V).toReal =
        ∑ x ∈ A, (cubicBodyTerm a Z d q g T V x).toReal := by
    rw [cubicBodyTally,tsum_eq_sum (s:=A)]
    · apply ENNReal.toReal_sum
      intro x _
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      by_cases hw : cubicBodyArchWeight a Z d g x.val = 0
      · rw [hw]
        exact ENNReal.zero_ne_top
      obtain ⟨hd,hp,_⟩ := cubicBodyArchWeight_support a Z d g x.val hw
      rw [cubicBodyArchWeight,dite_eq_left hd,ite_eq_left hp]
      let r := cubicShellSection (archPairOf (cubicNormalizedPair x.val hd)) (cubicShellScale K Z)
      obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
      obtain ⟨b,hb⟩ := cubicShellSection_equivalent v₀ (hInv v₀) x.val hd _ (cubicShellScale_pos (K:=K) Z hZ)
      let : Finite (MulAction.stabilizer (CubicArchGroup K) r) :=
        ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec _ hd r b hb).1
      exact (cubicArchWindowWeight_le_one r _ g _).trans_lt ENNReal.one_lt_top |>.ne
    · intro x hx
      rw [cubicBodyTerm,show cubicBodyArchWeight a Z d g x.val = 0 from
        by_contra fun h => hx (hA x h),mul_zero,mul_zero]
  rw [cubicShellSigned,he,he,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => cubicBodyTerm_real a Z d T U q g x

include hZ in
theorem cubicBodyArchWeight_eq (h : ∀ p, quarticShellSlice a Z p →
    Set.InjOn (fun w : CubicArchGroup K => w • cubicShellSection p (cubicShellScale K Z))
      (cubicSmallWindow K d))
    (f : TernaryCubic K) (hf : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (hp : quarticShellSlice a Z (archPairOf (cubicNormalizedPair f hf))) :
    cubicBodyArchWeight a Z d g f =
      if ∃ w ∈ cubicSmallWindow K d,
        archEmbed f = g • (w • cubicShellSection (archPairOf (cubicNormalizedPair f hf)) (cubicShellScale K Z))
      then (3^(Module.finrank ℚ K):ℝ≥0∞)⁻¹ else 0 := by
  rw [cubicBodyArchWeight,dite_eq_left hf,ite_eq_left hp]
  exact cubicShellWindowWeight_indicator _ hp.1.1 _ (cubicShellScale_pos Z hZ) _ (h _ hp) _ _

end SelmerRank.CubicPoint
