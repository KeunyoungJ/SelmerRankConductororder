import SelmerRank.WeilPairCoset
import SelmerRank.QuadricStabilizer
import SelmerRank.PfaffianSystem

/-! Actual U ∖ G(Kᵥ) bounds for integral and smooth arrivals in levels
four and five, including the singleton case. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3800
set_option Elab.async false
noncomputable section
open NumberField Set
open scoped Classical NumberField

namespace SelmerRank.WeilPairCoset
open WeilPairAction

theorem transfer_equiv {X Y : Type} {M : ℕ} (e : X ≃ Y)
    (h : Finite Y ∧ Nat.card Y ≤ M) : Finite X ∧ Nat.card X ≤ M := by
  let := h.1
  exact ⟨Finite.of_injective e e.injective,(Nat.card_congr e).trans_le h.2⟩

def setEquiv {X : Type} {s t : Set X} (h : s = t) : s ≃ t := by
  subst t
  exact Equiv.refl _

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

local instance localCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

section Four
open QuadricWeilLocal

theorem modelFour : IntegralModel v (four (LocalField v)) (groupU v) := by
  intro q
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := (mem_pair v x.val).mp hx
    exact ⟨x,h.1,h.2,rfl⟩
  · rintro ⟨x,hg,hh,rfl⟩
    exact ⟨x,(mem_pair v x.val).mpr ⟨hg,hh⟩,rfl⟩

def allFour (a : Fin 20 → LocalIntegers v) : Set (Coset (groupU v)) :=
  arrivals v (four (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ a)
    (localVectorIntegral v)

def goodFour (y : Fin 20 → LocalField v) : Prop :=
  ∃ b : Fin 20 → LocalIntegers v, y = (LocalIntegers v).subtype ∘ b ∧
    quadricDeltaStarData.eval (IsLocalRing.residue (LocalIntegers v) ∘ b) = 0 ∧
    ¬ quadricDeltaStarData.singular (IsLocalRing.residue (LocalIntegers v) ∘ b)

def smoothFour (a : Fin 20 → LocalIntegers v) : Set (Coset (groupU v)) :=
  arrivals v (four (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ a) (goodFour v)

theorem allFour_matrices (a : Fin 20 → LocalIntegers v) :
    matrixArrivals v (four (LocalField v)) ((LocalIntegers v).subtype ∘ a)
      (localVectorIntegral v) = admissibleQuadricCosets v a := by
  simp only [matrixArrivals,pow_one]
  rfl

theorem smoothFour_matrices (a : Fin 20 → LocalIntegers v) :
    matrixArrivals v (four (LocalField v)) ((LocalIntegers v).subtype ∘ a) (goodFour v) =
      smoothAdmissibleQuadricCosets v a := by
  ext p
  constructor
  · rintro ⟨g,h,he,⟨b,hb,hz,hs⟩,hp⟩
    exact ⟨g,h,b,by simpa only [pow_one] using he,hb,hz,hs,hp⟩
  · rintro ⟨g,h,b,he,hb,hz,hs,hp⟩
    exact ⟨g,h,by simpa only [pow_one] using he,⟨b,hb,hz,hs⟩,hp⟩

def allFourEquiv (a : Fin 20 → LocalIntegers v) :
    allFour v a ≃ admissibleQuadricCosets v a :=
  (arrivalEquiv v _ _ (modelFour v) _ _).trans (setEquiv (allFour_matrices v a))

def smoothFourEquiv (a : Fin 20 → LocalIntegers v) :
    smoothFour v a ≃ smoothAdmissibleQuadricCosets v a :=
  (arrivalEquiv v _ _ (modelFour v) _ _).trans (setEquiv (smoothFour_matrices v a))

theorem allFour_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ (w : FinitePrime K) (a : Fin 20 → LocalIntegers w),
      integralPolynomialValue w (quadricDiscriminantPolynomial ℤ) a ≠ 0 →
      Finite (allFour w a) ∧ Nat.card (allFour w a) ≤ w.asIdeal.absNorm^(C*quadricDiscriminantOrder w a) := by
  obtain ⟨C,hC,h⟩ := admissibleQuadricCosets_card (K:=K) QuadricTorus.finite
  refine ⟨C,hC,fun w a ha => ?_⟩
  exact transfer_equiv (allFourEquiv w a) (h w a ha)

theorem allFour_one (a : Fin 20 → LocalIntegers v)
    (ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a ≠ 0)
    (hν : quadricDiscriminantOrder v a = 0) : Nat.card (allFour v a) = 1 :=
  (Nat.card_congr (allFourEquiv v a)).trans
    (admissibleQuadricCosets_good_card v QuadricTorus.finite a ha hν)

theorem smoothFour_bound :
    ∃ C N : ℕ, ∀ (w : FinitePrime K),
      (24:LocalResidue w) ≠ 0 → (331776:LocalResidue w) ≠ 0 → (191102976:LocalResidue w) ≠ 0 →
      N < Nat.card (LocalResidue w) → ∀ (a : Fin 20 → LocalIntegers w),
      integralPolynomialValue w (quadricDiscriminantPolynomial ℤ) a ≠ 0 →
      Finite (smoothFour w a) ∧ Nat.card (smoothFour w a) ≤ C := by
  obtain ⟨C,N,h⟩ := QuadricStabilizer.smooth_cosets (K:=K)
  exact ⟨C,N,fun w h₁ h₂ h₃ hq a ha =>
    transfer_equiv (smoothFourEquiv w a) (h w h₁ h₂ h₃ hq a ha)⟩

end Four

section Five
open PfaffianWeilLocal

theorem modelFive : IntegralModel v (five (LocalField v)) (groupU v) := by
  intro q
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := (mem_pair v x.val).mp hx
    exact ⟨x,h.2,h.1,rfl⟩
  · rintro ⟨x,hg,hh,rfl⟩
    exact ⟨x,(mem_pair v x.val).mpr ⟨hh,hg⟩,rfl⟩

def allFive (a : Fin 50 → LocalIntegers v) : Set (Coset (groupU v)) :=
  arrivals v (five (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ a)
    (localVectorIntegral v)

def goodFive (hD : FisherPfaffianDiscriminantInput) (y : Fin 50 → LocalField v) : Prop :=
  ∃ b : Fin 50 → LocalIntegers v, y = (LocalIntegers v).subtype ∘ b ∧
    (pfaffianScaledDiscriminantData hD).eval (IsLocalRing.residue (LocalIntegers v) ∘ b) = 0 ∧
    ¬ (pfaffianScaledDiscriminantData hD).singular (IsLocalRing.residue (LocalIntegers v) ∘ b)

def smoothFive (hD : FisherPfaffianDiscriminantInput) (a : Fin 50 → LocalIntegers v) : Set (Coset (groupU v)) :=
  arrivals v (five (LocalField v)) (groupU v) ((LocalIntegers v).subtype ∘ a) (goodFive v hD)

theorem allFive_matrices (a : Fin 50 → LocalIntegers v) :
    matrixArrivals v (five (LocalField v)) ((LocalIntegers v).subtype ∘ a)
      (localVectorIntegral v) = admissiblePfaffianCosets v a := by
  rfl

theorem smoothFive_matrices (hD : FisherPfaffianDiscriminantInput) (a : Fin 50 → LocalIntegers v) :
    matrixArrivals v (five (LocalField v)) ((LocalIntegers v).subtype ∘ a) (goodFive v hD) =
      smoothAdmissiblePfaffianCosets v hD a := by
  ext p
  constructor
  · rintro ⟨g,h,he,⟨b,hb,hz,hs⟩,hp⟩
    exact ⟨g,h,b,he,hb,hz,hs,hp⟩
  · rintro ⟨g,h,b,he,hb,hz,hs,hp⟩
    exact ⟨g,h,he,⟨b,hb,hz,hs⟩,hp⟩

def allFiveEquiv (a : Fin 50 → LocalIntegers v) :
    allFive v a ≃ admissiblePfaffianCosets v a :=
  (arrivalEquiv v _ _ (modelFive v) _ _).trans (setEquiv (allFive_matrices v a))

def smoothFiveEquiv (hD : FisherPfaffianDiscriminantInput) (a : Fin 50 → LocalIntegers v) :
    smoothFive v hD a ≃ smoothAdmissiblePfaffianCosets v hD a :=
  (arrivalEquiv v _ _ (modelFive v) _ _).trans (setEquiv (smoothFive_matrices v hD a))

theorem allFive_bound (hInv : FisherPfaffianRelativeInvariantInput) :
    ∃ C : ℕ, 0 < C ∧ ∀ (w : FinitePrime K) (a : Fin 50 → LocalIntegers w),
      integralPolynomialValue w pfaffianDiscriminantPolynomial a ≠ 0 →
      Finite (allFive w a) ∧ Nat.card (allFive w a) ≤ w.asIdeal.absNorm^(C*pfaffianDiscriminantOrder w a) := by
  obtain ⟨C,hC,h⟩ := admissiblePfaffianCosets_card (K:=K) PfaffianTorus.finite hInv
  refine ⟨C,hC,fun w a ha => ?_⟩
  exact transfer_equiv (allFiveEquiv w a) (h w a ha)

theorem allFive_one (hInv : FisherPfaffianRelativeInvariantInput) (a : Fin 50 → LocalIntegers v)
    (ha : integralPolynomialValue v pfaffianDiscriminantPolynomial a ≠ 0)
    (hν : pfaffianDiscriminantOrder v a = 0) : Nat.card (allFive v a) = 1 :=
  (Nat.card_congr (allFiveEquiv v a)).trans
    (admissiblePfaffianCosets_good_card v PfaffianTorus.finite hInv a ha hν)

theorem smoothFive_bound (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ, ∀ (w : FinitePrime K),
      (30:LocalResidue w) ≠ 0 → (1296:LocalResidue w) ≠ 0 → (46656:LocalResidue w) ≠ 0 →
      N < Nat.card (LocalResidue w) → ∀ (a : Fin 50 → LocalIntegers w),
      integralPolynomialValue w pfaffianDiscriminantPolynomial a ≠ 0 →
      Finite (smoothFive w hD a) ∧ Nat.card (smoothFive w hD a) ≤ C := by
  obtain ⟨C,N,h⟩ := PfaffianSystem.smooth_cosets (K:=K) hInv hD N₀
  exact ⟨C,N,fun w h₁ h₂ h₃ hq a ha =>
    transfer_equiv (smoothFiveEquiv w hD a) (h w h₁ h₂ h₃ hq a ha)⟩

end Five

end SelmerRank.WeilPairCoset
