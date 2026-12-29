import SelmerRank.HigherLocalModels
import SelmerRank.CubicWeightDepth
import SelmerRank.QuadricTorusStability
import SelmerRank.PfaffianTorusWeights

/-! Local record weights on the Hessian-entry and Pfaffian lattices.
The content and full admissible coset counts use a common modulus;
solubility at that precision is isolated separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField ENNReal
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant HigherLocalModels HigherWeilMultiplicity WeilPairCoset
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)
    (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v

def content (m : ℕ) (x : Fin (n+1) → O) : Prop :=
  I.localVectorDepth v m x ∧ ¬I.localVectorDepth v (m+1) x

def placeWeight (m : ℕ) (sol : (Fin (n+1) → F) → Prop)
    (N : (Fin (n+1) → O) → ℕ) (x : Fin (n+1) → O) : ℝ :=
  if D.eval x ≠ 0 ∧ content I v m x ∧ sol ((LocalIntegers v).subtype ∘ x) then 1/N x else 0

theorem placeWeight_range (m : ℕ) (sol : (Fin (n+1) → F) → Prop)
    (N : (Fin (n+1) → O) → ℕ) (x : Fin (n+1) → O) :
    0 ≤ placeWeight I v m sol N x ∧ placeWeight I v m sol N x ≤ 1 := by
  unfold placeWeight
  split
  · refine ⟨by positivity,?_⟩
    by_cases h : N x = 0
    · simp [h]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.pos_of_ne_zero h)
  · exact ⟨le_rfl,zero_le_one⟩

theorem placeWeight_congr (m : ℕ) (sol : (Fin (n+1) → F) → Prop)
    (N : (Fin (n+1) → O) → ℕ) (x y : Fin (n+1) → O)
    (hx : D.eval x ≠ 0) (hy : D.eval y ≠ 0)
    (ho : localNatOrder v (D.eval y) = localNatOrder v (D.eval x))
    (j : ℕ) (hj : localNatOrder v (D.eval x) ≤ j) (he : localVectorCongruent v x y j)
    (hsol : sol ((LocalIntegers v).subtype ∘ x) ↔ sol ((LocalIntegers v).subtype ∘ y)) (hN : N x = N y) :
    placeWeight I v m sol N x = placeWeight I v m sol N y := by
  have h (a : ℕ) := I.localVectorDepth_congruent v a x y hx hy ho j hj he
  simp only [placeWeight,content,hx,hy,ne_eq,not_false_eq_true,true_and,h,hsol,hN]

def localFour (a : IntegralContent K) (x : Fin 20 → O) :=
  placeWeight quadricDeltaStarInvariantPair v (localNatOrder v 24 + (contentAt a v).toNat)
    solubleFour (fun y => Nat.card (admissibleQuadricCosets v y)) x

def localFive (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (a : IntegralContent K) (x : Fin 50 → O) :=
  placeWeight (pfaffianActualInvariantPair hD N₀) v (localNatOrder v 6 + (contentAt a v).toNat)
    solubleFive (fun y => Nat.card (admissiblePfaffianCosets v y)) x

def SolublePrecision (sol : ∀ v : FinitePrime K, (Fin (n+1) → LocalField v) → Prop)
    (c : ℕ) : Prop :=
  ∀ (v : FinitePrime K) (x y : Fin (n+1) → LocalIntegers v),
    D.eval x ≠ 0 →
    localVectorCongruent v x y (c*(1+localNatOrder v (D.eval x))) →
    (sol v ((LocalIntegers v).subtype ∘ x) ↔ sol v ((LocalIntegers v).subtype ∘ y))

theorem record_congr (a : IntegralContent K) (b c : ℕ) (hc : 0 < c)
    (sol : ∀ v : FinitePrime K, (Fin (n+1) → LocalField v) → Prop)
    (hsol : SolublePrecision (D:=D) sol c)
    (N : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℕ)
    (hN : ∀ (S T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      N v (x v) = N v (y v))
    (S T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1))
    (hv : v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T)) (hx : D.eval (x v) ≠ 0)
    (he : localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v)) :
    placeWeight I v (localNatOrder v b + (contentAt a v).toNat) (sol v) (N v) (x v) =
      placeWeight I v (localNatOrder v b + (contentAt a v).toNat) (sol v) (N v) (y v) := by
  obtain ⟨hy,ho,_⟩ := D.selectedRecord_localLabels S T x y c hc v hv hx he
  refine placeWeight_congr I v _ _ _ _ _ hx hy ho _ ?_ he ?_ (hN S T x y v hv hx he)
  · rw [D.selectedRecord_precision S T x c v hv]
    nlinarith
  · rw [D.selectedRecord_precision S T x c v hv] at he
    exact hsol v _ _ hx he

theorem precision_up (sol : ∀ v : FinitePrime K, (Fin (n+1) → LocalField v) → Prop)
    (c j : ℕ) (hc : c ≤ j) (h : SolublePrecision (D:=D) sol c) :
    SolublePrecision (D:=D) sol j := by
  intro v x y hx he
  exact h v x y hx fun i => localResidueIdeal_mono v (Nat.mul_le_mul_right _ hc) (he i)

theorem four_precision (a : IntegralContent K) (k : ℕ)
    (hsol : SolublePrecision (D:=quadricDeltaStarData) (K:=K) (fun _ => solubleFour) k) :
    ∃ c : ℕ, 0 < c ∧ ∀ (S T : Finset (FinitePrime K)) (x y : AdelicVectors K 20) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (quadricDeltaStarData.selectedIdeal S x T) →
      quadricDeltaStarData.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S (quadricDeltaStarData.selectedIdeal S x T) c v) →
      localFour v a (x v) = localFour v a (y v) := by
  obtain ⟨j,hj,h⟩ := QuadricTorus.quadric_selectedRecord_cosets_actual (K:=K)
  let c := max k j
  refine ⟨c,hj.trans_le (le_max_right _ _),fun S T x y v hv hx he => ?_⟩
  refine record_congr quadricDeltaStarInvariantPair v a 24 c (hj.trans_le (le_max_right _ _))
    (fun _ => solubleFour) (precision_up _ k c (le_max_left _ _) hsol)
    (fun v z => Nat.card (admissibleQuadricCosets v z)) ?_ S T x y hv hx he
  intro A B u z w hw hu hc
  have hh : recordPrecisionOrder A (quadricDeltaStarData.selectedIdeal A u B) j w ≤
      recordPrecisionOrder A (quadricDeltaStarData.selectedIdeal A u B) c w := by
    rw [quadricDeltaStarData.selectedRecord_precision A B u j w hw,
      quadricDeltaStarData.selectedRecord_precision A B u c w hw]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  rw [(h A B u z w hw hu fun i => localResidueIdeal_mono w hh (hc i)).1]

theorem five_precision (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair)
    (a : IntegralContent K) (k : ℕ)
    (hsol : SolublePrecision (D:=pfaffianScaledDiscriminantData hD) (K:=K) (fun _ => solubleFive) k) :
    ∃ c : ℕ, 0 < c ∧ ∀ (S T : Finset (FinitePrime K)) (x y : AdelicVectors K 50) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) →
      (pfaffianScaledDiscriminantData hD).eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v)
        (recordPrecisionOrder S ((pfaffianScaledDiscriminantData hD).selectedIdeal S x T) c v) →
      localFive v hD N₀ a (x v) = localFive v hD N₀ a (y v) := by
  obtain ⟨j,hj,h⟩ := PfaffianTorus.pfaffian_selectedRecord_cosets_actual (K:=K) hInv hD
  let c := max k j
  refine ⟨c,hj.trans_le (le_max_right _ _),fun S T x y v hv hx he => ?_⟩
  refine record_congr (pfaffianActualInvariantPair hD N₀) v a 6 c (hj.trans_le (le_max_right _ _))
    (fun _ => solubleFive) (precision_up _ k c (le_max_left _ _) hsol)
    (fun v z => Nat.card (admissiblePfaffianCosets v z)) ?_ S T x y hv hx he
  intro A B u z w hw hu hc
  have hh : recordPrecisionOrder A ((pfaffianScaledDiscriminantData hD).selectedIdeal A u B) j w ≤
      recordPrecisionOrder A ((pfaffianScaledDiscriminantData hD).selectedIdeal A u B) c w := by
    rw [(pfaffianScaledDiscriminantData hD).selectedRecord_precision A B u j w hw,
      (pfaffianScaledDiscriminantData hD).selectedRecord_precision A B u c w hw]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  rw [(h A B u z w hw hu fun i => localResidueIdeal_mono w hh (hc i)).1]

end SelmerRank.HigherRecord
