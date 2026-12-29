import SelmerRank.HigherKramerOddHalfRationalX
import SelmerRank.HigherKramerOddCompletionCard
import SelmerRank.HigherKramerUniqueRoot
import SelmerRank.HigherKramerOddNormGenerator

/-! At multiplicative reduction with odd pair order the norm
is surjective. Otherwise each point is a sum of a fixed and
an anti-invariant point, both divisible by two. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerOddNormDirectChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_odd_pair_norm_direct (hv : (2:LocalResidue v) ≠ 0)
    (d : Kˣ) (he : ordPrime K v d = 0) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (hc : (2:ℤ) ∣ completionOrder v (3*r))
    (hd : w (-3*r^2-4*W.a₄) < w (3*r)^2) (ho : ¬ (2:ℤ) ∣ completionOrder v (-3*r^2-4*W.a₄)) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 0 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let i := algebraMap F L
  let : CharZero L := charZero_of_injective_algebraMap i.injective
  let V := W⁄L
  let : V.IsShortNF := by constructor <;> simp [V,WeierstrassCurve.baseChange]
  let D := -3*r^2-4*W.a₄
  have hD : ∀ z : L, z^2 ≠ i D := fun z hz => ho (kramer_quadratic_square v d he h D z hz)
  have hF : ∀ z : F, z^2 ≠ D := fun z hz => hD (i z) (by rw [←map_pow,hz])
  have hV : shortRhs V (i r) = 0 := by
    simpa [shortRhs,V,WeierstrassCurve.baseChange] using congrArg i hr
  have hVL : ∀ z : L, z^2 ≠ -3*(i r)^2-4*V.a₄ := by
    simpa [D,V,WeierstrassCurve.baseChange,map_ofNat] using hD
  have hcard := (kramer_odd_completion_card v hv d h W).trans
    (kramer_unique_root_card V V.Δ'.ne_zero _ hV hVL)
  have hn : ∃ P : V.toAffine.Point, ∀ Q, 2 • Q ≠ P := by
    by_contra! e
    let : Unique (DivisionQuotient V.toAffine.Point 2) := ⟨⟨0⟩,fun z => by
      induction z using QuotientAddGroup.induction_on with
      | _ X => exact (QuotientAddGroup.eq_zero_iff _).mpr (e X)⟩
    rw [Nat.card_unique] at hcard
    contradiction
  obtain ⟨P,hP⟩ := hn
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  let g := finiteExtensionGaloisMap W σ
  let j := finiteExtensionPointMap («L»:=L) W
  have hdiv (T : V.toAffine.Point) (hT : g T = T ∨ g T = -T) : ∃ Q, 2 • Q = T := by
    cases T with
    | zero => exact ⟨0,nsmul_zero _⟩
    | some x y hxy =>
      have hx : σ x = x := by
        rcases hT with hT|hT
        · exact (Affine.Point.some.inj hT).1
        · rw [Affine.Point.neg_some] at hT
          exact (Affine.Point.some.inj hT).1
      obtain ⟨z,hz⟩ := hilbert_fixed_field a h σ hσ x hx
      subst x
      exact kramer_odd_half_rational_x v hv d he h W r hr hc hd ho z y hxy
  apply kramer_odd_norm_generator v hv a h W (kramer_unique_root_card W W.Δ'.ne_zero r hr hF) P
  intro B hB
  have h₁ : g (j B) = j B := (finiteExtensionPointMap_fixed W _).mp ⟨B,rfl⟩ σ
  have h₂ : P + g P = 2 • j B := by
    rw [←map_nsmul,hB,ellipticNorm_map,quadratic_trace_pair W σ hσ (quadraticField_finrank a h)]
  obtain ⟨Q,hQ⟩ := hdiv (j B) (Or.inl h₁)
  obtain ⟨R,hR⟩ := hdiv (P-j B) (Or.inr (by
    rw [map_sub,h₁]
    rw [two_nsmul] at h₂
    rw [show g P = j B+j B-P by rw [←h₂]; abel]
    abel))
  apply hP (R+Q)
  rw [two_nsmul] at hR hQ ⊢
  calc
    R+Q+(R+Q) = (R+R)+(Q+Q) := by abel
    _ = P := by rw [hR,hQ,sub_add_cancel]

end SelmerRank.HigherRecord


