import SelmerRank.CubicPrecisionRoot
import SelmerRank.CubicPrecisionChart

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {F : Type} [Field F]
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem cubic_deep_first_point (f : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discriminant v ≠ 0) (ν : ℕ)
    (hn : localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf)) ≤ ν)
    (h0 : localValuation v (f.coordinates 0) ≤ residueThreshold (2*ν+1)) :
    f.HasPoint := by
  have hu : residueThreshold (ν+1) < localValuation v (f.coordinates 1) ∨
      residueThreshold (ν+1) < localValuation v (f.coordinates 2) := by
    by_contra! hh
    have h₀ : localValuation v (f.coordinates 0) ≤ residueThreshold (ν+1) :=
      h0.trans (residueThreshold_antitone (by omega))
    have hm := ternaryCubicDiscriminant_mem_first (f.localIntegralCoeffs v hf)
      (localResidueIdeal v (ν+1)) h₀ hh.1 hh.2
    rcases (localResidueIdeal_iff v _ _).mp hm with hz|hl
    · exact hd (by rw [← f.localIntegralDiscriminant_map v hf,hz,ZeroMemClass.coe_zero])
    · omega
  rcases hu with h|h
  · obtain ⟨z,hz⟩ := cubic_strong_zero_of_precision v _ _ _ _ (hf 6) (hf 3) (hf 1) ν h h0
    refine ⟨![1,z,0],fun hh => one_ne_zero (congrFun hh 0),?_⟩
    change f.evalAt 1 z 0 = 0
    rw [TernaryCubic.evalAt_eq]
    linear_combination hz
  · obtain ⟨z,hz⟩ := cubic_strong_zero_of_precision v _ _ _ _ (hf 9) (hf 5) (hf 2) ν h h0
    refine ⟨![1,0,z],fun hh => one_ne_zero (congrFun hh 0),?_⟩
    change f.evalAt 1 0 z = 0
    rw [TernaryCubic.evalAt_eq]
    linear_combination hz

theorem cubicLocalSoluble_precision_one_way (hInv : FisherCubicDiscriminantInvariant v)
    (f h : TernaryCubic (LocalField v)) (hh : h.IsLocalIntegral v) (hd : h.discriminant v ≠ 0)
    (j : ℕ) (hj : 2*localNatOrder v (ternaryCubicDiscriminant (h.localIntegralCoeffs v hh))+1 ≤ j)
    (he : f.LocalCongruent v h j) (hs : f.HasPoint) : h.HasPoint := by
  obtain ⟨g,hg,h0⟩ := cubic_local_first_point v f hs
  have hgn := localGL_det_ne_zero v hg
  have hhg := h.transform_localGL_integral v hh g hg
  have hdg := hInv h g hgn
  have hi : ternaryCubicDiscriminant ((h.transform g).localIntegralCoeffs v hhg) =
      ternaryCubicDiscriminant (h.localIntegralCoeffs v hh) := by
    apply Subtype.ext
    rw [TernaryCubic.localIntegralDiscriminant_map,TernaryCubic.localIntegralDiscriminant_map,hdg]
  have he' := cubicLocalCongruent_integral_transform v f h j he g hg 0
  rw [h0,zero_sub,Valuation.map_neg] at he'
  apply (h.hasPoint_transform_iff g hgn).mp
  exact cubic_deep_first_point v _ hhg (hdg.trans_ne hd)
    (localNatOrder v (ternaryCubicDiscriminant (h.localIntegralCoeffs v hh))) (by rw [hi])
    (he'.trans (residueThreshold_antitone hj))

/-- Every finite place admits precision 2ν+1 for the actual projective point test. -/
theorem cubicLocalSoluble_iff_of_congruent (hInv : FisherCubicDiscriminantInvariant v)
    (f h : TernaryCubic (LocalField v)) (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v)
    (hd : f.discriminant v ≠ 0) (j : ℕ)
    (hj : 2*localNatOrder v (ternaryCubicDiscriminant (f.localIntegralCoeffs v hf))+1 ≤ j)
    (he : f.LocalCongruent v h j) : f.HasPoint ↔ h.HasPoint := by
  have hdf : ternaryCubicDiscriminant (f.localIntegralCoeffs v hf) ≠ 0 := by
    intro hz
    exact hd (by rw [←f.localIntegralDiscriminant_map v hf,hz,ZeroMemClass.coe_zero])
  obtain ⟨hdi,hν⟩ := localNatOrder_eq_of_congruent v hdf j (by omega)
    (cubicLocalCongruent_discriminant v f h hf hh j he)
  have hdh : h.discriminant v ≠ 0 := by
    rw [←h.localIntegralDiscriminant_map v hh]
    exact fun hz => hdi (Subtype.ext hz)
  exact ⟨cubicLocalSoluble_precision_one_way v hInv f h hh hdh j (by rwa [hν]) he,
    cubicLocalSoluble_precision_one_way v hInv h f hf hd j hj (TernaryCubic.localCongruent_symm v he)⟩

end SelmerRank
