import SelmerRank.ArchSignLaw
import SelmerRank.ArchLatticeError

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module
open scoped NumberField Classical ENNReal Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def archSignedCut (Z W : ℝ) (s : RealPlaces K → Bool) : Set (ArchPair K) :=
  archConductorCut Z W ∩ {p | archSigns p = s}

theorem archDiscriminant_real_definable (v : RealPlaces K) :
    RealExpScalar (ArchPair K) (fun p => (archDiscriminant p).1 v) := by
  let A := (realPlaceLinear v).comp (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K))
  let B := (realPlaceLinear v).comp (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K))
  exact (RealExpScalar.const (-16)).mul
    (((RealExpScalar.const 4).mul ((RealExpScalar.linear A).pow 3)).add
      ((RealExpScalar.const 27).mul ((RealExpScalar.linear B).pow 2)))

theorem archSign_definable (s : RealPlaces K → Bool) :
    RealExpRegion (ArchPair K) (fun p => archSigns p = s) := by
  rw [show (fun p : ArchPair K => archSigns p = s) = fun p => ∀ v : RealPlaces K, archSigns p v = s v by
    funext p; exact propext funext_iff]
  apply RealExpRegion.all
  intro v
  cases h : s v
  · have he : (fun p : ArchPair K => archSigns p v = false) =
        fun p => 0 ≤ (archDiscriminant p).1 v := by funext p; simp [archSigns]
    rw [he]
    exact RealExpRegion.le (RealExpScalar.const 0) (archDiscriminant_real_definable v)
  · have he : (fun p : ArchPair K => archSigns p v = true) =
        fun p => (archDiscriminant p).1 v < 0 := by funext p; simp [archSigns]
    rw [he]
    exact RealExpRegion.lt (archDiscriminant_real_definable v) (RealExpScalar.const 0)

def archSignedFamily (s : RealPlaces K → Bool) (x : ArchLatticeParameters K × (ArchCoordIndex K → ℝ)) : Prop :=
  archLatticeFamily x ∧ archSigns (translatedArchPoint K x) = s

theorem archSignedFamily_definable (s : RealPlaces K → Bool) : RealExpRegion _ (archSignedFamily s) :=
  archLatticeFamily_definable.and ((archSign_definable s).comp (translatedArchPoint K))

theorem archSignedFamily_bounded (s : RealPlaces K → Bool) (t : ArchLatticeParameters K) :
    Bornology.IsBounded {x : ArchCoordIndex K → ℝ | archSignedFamily s (t,x)} :=
  (archLatticeFamily_bounded t).subset fun _ h => h.1

set_option maxHeartbeats 1500000 in
theorem archSignedLatticeDiscrepancy (hBW : BarroeroWidmerInput) (a : IntegralContent K) (s : RealPlaces K → Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z W : ℝ) (t : ArchPair K) (m : IntegralContent K), 1 ≤ Z →
      latticeDiscrepancy (coordinateLattice a m) {x | archSignedFamily s ((Z,W,t),x)} ≤
        C*Z^(5/6-latticeSaving K) := by
  have hI : Nonempty (ArchCoordIndex K) := by
    have hc : 0 < Fintype.card (index K) := by rw [archCoordinates_index_card]; exact Module.finrank_pos
    let := Fintype.card_pos_iff.mp hc
    infer_instance
  obtain ⟨B,hB,hBW'⟩ := hBW (ArchCoordIndex K) (ArchLatticeParameters K) (archSignedFamily s)
    (archSignedFamily_definable s) (archSignedFamily_bounded s)
  obtain ⟨R,hR,hbox⟩ := archLatticeFamily_box (K := K)
  obtain ⟨d,hd,hd',hsep⟩ := coordinateLattice_separation a
  refine ⟨B*(2:ℝ)^(Fintype.card (ArchCoordIndex K))*(2*R/d)^(2*Module.finrank ℚ K),by positivity,?_⟩
  intro Z W t m hZ
  let l : ArchCoordIndex K → ℝ := fun i => -(archCoordinates K t i)-archCoordRadius R Z i
  let u : ArchCoordIndex K → ℝ := fun i => -(archCoordinates K t i)+archCoordRadius R Z i
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hu : ∀ i, l i ≤ u i := by
    intro i
    have h := (Real.rpow_pos_of_pos hZ0 (latticeSaving K)).le.trans (archCoordRadius_lower hR hZ i)
    dsimp [l,u]
    linarith
  apply (hBW' (Z,W,t) (coordinateLattice a m)).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (projectedLatticeError_le_box (coordinateLattice a m) {x | archSignedFamily s ((Z,W,t),x)} l u
      (fun x hx => hbox Z W t hZ0 x hx.1) hu hd (hsep m)) hB)
  have he (i : ArchCoordIndex K) : u i-l i = 2*archCoordRadius R Z i := by dsimp [u,l]; ring
  simp_rw [he]
  have hh := archCoordWidths_sum (K := K) R Z d hR hZ hd hd'
  rw [mul_assoc B,mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [mul_assoc]
  convert hh using 1
  congr 1
  ext T
  simp

end SelmerRank
