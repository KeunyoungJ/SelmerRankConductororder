import SelmerRank.CubicShellMass
import SelmerRank.CubicCompletionVolume
import SelmerRank.QuarticBodyHaarMain

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical NumberField ENNReal

namespace SelmerRank.CubicPoint
open CubicArchVolume QuarticArchChart HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {P D : Type}
variable (a : IntegralContent K) (S : Finset (FinitePrime K)) (c : ℕ)
    (Ω : (P × ArchPair K) × D → Prop) (u : CubicBodyLabels K c → ℝ)
    (t : CubicBodyLabels K c → P)

def cubicShellLabelWeight (Z : ℝ) (l : CubicBodyLabels K c) : ℝ :=
  u l * volume.real (shellBase Ω a Z (t l)) / QuarticPoint.bodyShellBound a Z

theorem cubicShellLabelWeight_abs (hu : ∀ l, |u l| ≤ 1) (Z : ℝ) (hZ : 0 < Z) :
    ∀ l, |cubicShellLabelWeight a c Ω u t Z l| ≤ 1 := by
  intro l
  rw [cubicShellLabelWeight,abs_div,abs_mul,abs_of_nonneg measureReal_nonneg,
    abs_of_pos (QuarticPoint.bodyShellBound_pos a Z hZ),
    div_le_iff₀ (QuarticPoint.bodyShellBound_pos a Z hZ),one_mul]
  exact (mul_le_of_le_one_left measureReal_nonneg (hu l)).trans
    (QuarticPoint.shellBase_le_bound a Ω Z hZ _)

theorem cubicShellLabelWeight_coeff (I : NonzeroIntegralIdeal K)
    (z : CubicRecordCylinders S I c) (Z : ℝ) (hZ : 0 < Z) :
    QuarticPoint.bodyShellBound a Z * cubicRecordCoefficient a S I c (cubicShellLabelWeight a c Ω u t Z) z =
      cubicRecordCoefficient a S I c u z * volume.real (shellBase Ω a Z (cubicRecordParameter S I c t z)) := by
  have hb := (QuarticPoint.bodyShellBound_pos a Z hZ).ne'
  unfold cubicRecordCoefficient
  split
  · unfold signedRecordWeight cubicShellLabelWeight cubicRecordParameter
    field_simp
  · simp

def cubicArchScale (K : Type) [Field K] [NumberField K] (d : ℝ) : ℝ :=
  (archFactor K d).toReal / ZLattice.covolume (mixedEmbedding.integerLattice K)^10

theorem cubicArchScale_nonneg (d : ℝ) : 0 ≤ cubicArchScale K d := by
  unfold cubicArchScale
  positivity

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem cubicShellCylinderMain_integral (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hc : 6 ≤ c) (hΩ : RealExpRegion _ Ω) {B d : ℝ}
    (h : GoodWindow K B d) (hd : 0 < d) (ha : ShellBound a B)
    (Y Z : ℝ) (hZ : 0 < Z) (q : CubicAdelicClass K) (g : CubicArchGroup K) :
    cubicBodyCylinderMain a S c (cubicShellWindowGraph Ω d) u
      (fun l => cubicShellParams a Z g (t l)) q Y =
      cubicArchScale K d * QuarticPoint.bodyShellBound a Z *
        ∫ y, bodyFiniteTrunc a S c (cubicShellLabelWeight a c Ω u t Z) Y y ∂vectorLaw K 10 := by
  rw [cubicBodyCylinderMain,(bodyFiniteTrunc_integral a S c _ hInv hc Y).2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  let : Fintype (CubicRecordCylinders S I c) :=
    @Fintype.ofFinite _ (cubicRecordCylinders_finite S I c)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc (cubicArchScale K d),←mul_assoc (QuarticPoint.bodyShellBound a Z),
    cubicShellLabelWeight_coeff a S c Ω u t I z Z hZ,cubicArchScale,cubicCoefficientLattice_covolume]
  let x := cubicRecordParameter S I c t z
  have he : cubicRecordWindow (cubicShellWindowGraph Ω d)
      (cubicRecordParameter S I c (fun l => cubicShellParams a Z g (t l)) z) =
      cubicShellWindow Ω d a Z g x := (cubicShellWindow_eq ..).symm
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  rw [he,shellWindow_volume_real v₀ (hInv v₀) h hd a ha Z hZ g x hΩ]
  ring

def cubicShellHaarMain (d Z : ℝ) : ℝ :=
  cubicArchScale K d * QuarticPoint.bodyShellBound a Z *
    ∫ y, bodyFiniteFull a S c (cubicShellLabelWeight a c Ω u t Z) y ∂vectorLaw K 10

theorem cubicShellCylinderMain_haar_tail (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (hs : ∀ v : FinitePrime K, FisherSillsCubicSmoothPoint (LocalResidue v))
    (hS : quarticWeightExceptionalPlaces a ⊆ S)
    (hc : 6 ≤ c) (hΩ : RealExpRegion _ Ω) (hu : ∀ l, |u l| ≤ 1) {B d : ℝ}
    (h : GoodWindow K B d) (hd : 0 < d) (ha : ShellBound a B)
    (δ Z : ℝ) (hZ : 0 < Z) (q : CubicAdelicClass K) (g : CubicArchGroup K) :
    |cubicShellHaarMain a S c Ω u t d Z - cubicBodyCylinderMain a S c (cubicShellWindowGraph Ω d) u
      (fun l => cubicShellParams a Z g (t l)) q (Z^δ)| ≤
      (cubicArchScale K d * QuarticPoint.bodyShellBound a 1 * bodyRecordPenalty S 1) *
        Z^(5/6-δ/48:ℝ) := by
  have hm := cubicArchScale_nonneg (K:=K) d
  have hb := QuarticPoint.bodyShellBound_pos a Z hZ
  rw [cubicShellHaarMain,cubicShellCylinderMain_integral a S c Ω u t hInv hc hΩ h hd ha _ Z hZ q g,
    ←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hm hb.le)]
  refine (mul_le_mul_of_nonneg_left (bodyFiniteFull_penalty a S c _ hInv hs hS hc
    (cubicShellLabelWeight_abs a c Ω u t hu Z hZ) _ (by positivity)) (mul_nonneg hm hb.le)).trans_eq ?_
  have hn := zero_lt_one.trans_le (excessNorm_one_le a)
  rw [QuarticPoint.bodyShellBound,QuarticPoint.bodyShellBound,bodyRecordPenalty,bodyRecordPenalty,
    ←mul_assoc ((excessNorm a)^12) 2 Z,Real.mul_rpow (by positivity) hZ.le,
    Real.one_rpow,div_one,mul_one,←Real.rpow_mul hZ.le,Real.rpow_sub hZ,
    show δ*(1/48:ℝ)=δ/48 by ring]
  ring

end SelmerRank.CubicPoint
