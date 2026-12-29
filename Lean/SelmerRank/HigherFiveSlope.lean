import SelmerRank.PfaffianTorusWeights
import SelmerRank.LocalIntegerCartan
import SelmerRank.LocalOrdersDensity

/-! Valuation bounds for the signed Pfaffians and differential quadrics
of a lattice model. Exponents are in span, congruence order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix SelmerRank.PfaffianTorus
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "V" => localValuation v
local notation "E" => WithZero.exp

def fiveEntryBound (x : Fin 50 → F) (p q : Exponents) : Prop :=
  ∀ r i j, V (pfaffianCoordinateMatrices x r i j) ≤ E (p r + q i + q j)


theorem five_signed_bound (x : Fin 50 → F) (p q : Exponents)
    (hx : fiveEntryBound v x p q) (i r s : Fin 5) :
    V (pfaffianOrderedCoefficient x i r s) ≤ E (p r + p s + (∑ j, q j) - q i) := by
  have h (a b c d : Fin 5) (he : q a + q b + q c + q d + q i = ∑ j, q j) :
      V (pfaffianCoordinateMatrices x r a b * pfaffianCoordinateMatrices x s c d) ≤
        E (p r + p s + (∑ j, q j) - q i) := by
    rw [map_mul]
    refine (mul_le_mul' (hx r a b) (hx s c d)).trans_eq ?_
    rw [←WithZero.exp_add]
    congr 1
    omega
  have e := four q i
  unfold pfaffianOrderedCoefficient
  dsimp only
  rw [map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul]
  exact (localValuation v).map_add_le ((localValuation v).map_sub_le (h _ _ _ _ e) (h _ _ _ _ (by omega))) (h _ _ _ _ (by omega))

theorem five_derivative_bound (x : Fin 50 → F) (p q : Exponents)
    (hx : fiveEntryBound v x p q) (i r s : Fin 5) :
    V (pfaffianDerivativeCoefficient x i r s) ≤ E (p r + p s + (∑ j, q j) - q i) := by
  apply (localValuation v).map_add_le (five_signed_bound v x p q hx i r s)
  rw [add_comm (p r) (p s)]
  exact five_signed_bound v x p q hx i s r


theorem five_omega_bound (x : Fin 50 → F) (p q : Exponents)
    (hx : fiveEntryBound v x p q) (hd : (∑ j, p j) + 2 * (∑ j, q j) = 0)
    (a : Fin 10) (r s : Fin 5) :
    V (pfaffianOmegaOrderedCoefficient x a r s) ≤
      E (p r + p s - (p (pfaffianIndexPair a).1 + p (pfaffianIndexPair a).2)) := by
  let b := pfaffianOmegaComplement a
  have h : V (b.2.2.2 : F) = 1 := by
    fin_cases a <;> simp [b,pfaffianOmegaComplement]
  unfold pfaffianOmegaOrderedCoefficient
  dsimp only
  rw [map_mul,h,one_mul]
  apply (localValuation v).map_sum_le
  intro i _
  apply (localValuation v).map_sum_le
  intro j _
  rw [map_mul,map_mul]
  refine (mul_le_mul' (mul_le_mul' (five_derivative_bound v x p q hx i b.1 r)
    (hx b.2.1 i j)) (five_derivative_bound v x p q hx j b.2.2.1 s)).trans_eq ?_
  rw [←WithZero.exp_add,←WithZero.exp_add]
  congr 1
  have he : p b.1 + p b.2.1 + p b.2.2.1 +
      (p (pfaffianIndexPair a).1 + p (pfaffianIndexPair a).2) = ∑ j, p j := complement p a
  omega


theorem five_matrix_bound (x : Fin 50 → F) (p q : Exponents)
    (hx : fiveEntryBound v x p q) (hd : (∑ j, p j) + 2 * (∑ j, q j) = 0)
    (i j : Fin 15) :
    V (pfaffianDiscriminantMatrix x i j) ≤
      E (columns p j - rows p (fun k => q k - ∑ l, q l) i) := by
  let c := pfaffianQuadraticMonomial j
  have h (B : Fin 5 → Fin 5 → F) (w : ℤ)
      (hB : ∀ r s, V (B r s) ≤ E (p r + p s - w)) :
      V (orderedQuadraticCoeff B j) ≤ E (columns p j - w) := by
    apply (localValuation v).map_add_le (hB c.1 c.2)
    split
    · exact (map_zero _).trans_le bot_le
    · change V (B c.2 c.1) ≤ E (p c.1 + p c.2 - w)
      rw [add_comm (p c.1) (p c.2)]
      exact hB _ _
  rw [pfaffianDiscriminantMatrix,rows]
  split
  · apply h
    intro r s
    rw [sub_sub_eq_add_sub]
    exact five_signed_bound v x p q hx _ r s
  · exact h _ _ (five_omega_bound v x p q hx hd _)

theorem five_det_bound (x : Fin 50 → F) (p q : Exponents)
    (hx : fiveEntryBound v x p q) (hd : (∑ j, p j) + 2 * (∑ j, q j) = 0)
    (hi : ∀ i j, V (pfaffianDiscriminantMatrix x i j) ≤ 1) (k : ℤ) :
    V (pfaffianDiscriminant x) ≤ E
      ((∑ i, max 0 (k - rows p (fun t => q t - ∑ l, q l) i)) -
        ∑ j, max 0 (k - columns p j)) := by
  let b := rows p (fun t => q t - ∑ l, q l)
  let a := columns p
  rw [pfaffianDiscriminant,det_apply']
  apply (localValuation v).map_sum_le
  intro σ _
  rw [map_mul,map_prod,show V ((σ.sign : ℤ) : F) = 1 from by
    rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h],one_mul]
  let w := fun j => max 0 (k - b (σ j)) - max 0 (k - a j)
  have h (j : Fin 15) : V (pfaffianDiscriminantMatrix x (σ j) j) ≤ E (w j) := by
    by_cases h' : a j ≥ k
    · refine (hi _ _).trans ?_
      rw [←WithZero.exp_zero,WithZero.exp_le_exp]
      change 0 ≤ max 0 (k - b (σ j)) - max 0 (k - a j)
      rw [max_eq_left (sub_nonpos.mpr h'),sub_zero]
      exact le_max_left _ _
    · refine (five_matrix_bound v x p q hx hd _ _).trans ?_
      rw [WithZero.exp_le_exp]
      change a j - b (σ j) ≤ max 0 (k - b (σ j)) - max 0 (k - a j)
      rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h'))]
      linarith [le_max_right 0 (k - b (σ j))]
  refine (Finset.prod_le_prod (fun j _ => h j)).trans_eq ?_
  rw [localValuation_prod_exp]
  congr 1
  dsimp [w]
  rw [Finset.sum_sub_distrib,Equiv.sum_comp σ (fun i => max 0 (k - b i))]


theorem five_slope (x : Fin 50 → LocalIntegers v) (p q : Exponents)
    (hx : fiveEntryBound v ((LocalIntegers v).subtype ∘ x) p q)
    (hd : (∑ j, p j) + 2 * (∑ j, q j) = 0)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (k : ℤ) :
    (∑ i, max 0 (k - 2 * p i)) ≤ 1 + ∑ i, max 0 (k - (q i - ∑ j, q j)) := by
  let φ := (LocalIntegers v).subtype
  have hi (i j : Fin 15) : V (pfaffianDiscriminantMatrix (φ ∘ x) i j) ≤ 1 := by
    rw [show pfaffianDiscriminantMatrix (φ ∘ x) = _ from pfaffianDiscriminantMatrix_map x φ]
    exact (pfaffianDiscriminantMatrix x i j).property
  have h := five_det_bound v (φ ∘ x) p q hx hd hi k
  rw [show pfaffianDiscriminant (φ ∘ x) = _ from (pfaffianDiscriminant_map x φ).symm] at h
  change V (↑(pfaffianDiscriminant x) : F) ≤ _ at h
  rw [localNatOrder_val v _ hn,residueThreshold,WithZero.exp_le_exp] at h
  have e : (∑ j, max 0 (k - columns p j)) -
      (∑ i, max 0 (k - rows p (fun t => q t - ∑ l, q l) i)) =
      (∑ i, max 0 (k - 2 * p i)) - ∑ i, max 0 (k - (q i - ∑ j, q j)) := by
    simp [Fin.sum_univ_succ,columns,rows,pfaffianQuadraticMonomial,pfaffianIndexPair,two_mul]
    ring
  omega


theorem five_slope_end (p q : Exponents) (i j : Fin 5) (hij : i ≠ j)
    (hq : ∀ t, q i ≤ q t)
    (h : ∀ k : ℤ, (∑ t, max 0 (k - 2 * p t)) ≤ 1 + ∑ t, max 0 (k - (q t - ∑ u, q u))) :
    (q i - ∑ u, q u) - 1 ≤ 2 * p i ∧
      (2 * p i ≤ 2 * p j → q i - ∑ u, q u ≤ 2 * p j) := by
  let k := q i - ∑ u, q u
  have he : (∑ t, max 0 (k - (q t - ∑ u, q u))) = 0 :=
    Finset.sum_eq_zero fun t _ => max_eq_left (by dsimp [k]; linarith [hq t])
  have hu := h k
  rw [he,add_zero] at hu
  have hl : max 0 (k - 2 * p i) + max 0 (k - 2 * p j) ≤ 1 := by
    refine le_trans ?_ hu
    rw [←Finset.sum_pair (f:=fun t => max 0 (k - 2 * p t)) hij]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    exact fun _ _ _ => le_max_left _ _
  change k - 1 ≤ 2 * p i ∧ _
  omega


theorem five_cartan_constant (p q : Exponents) (hp : Monotone p) (hq : Monotone q)
    (h : ∀ k : ℤ, (∑ t, max 0 (k - 2 * p t)) ≤ 1 + ∑ t, max 0 (k - (q t - ∑ u, q u)))
    (h' : ∀ k : ℤ, (∑ t, max 0 (k - 2 * (-p) t)) ≤ 1 + ∑ t, max 0 (k - ((-q) t - ∑ u, (-q) u)))
    (ha : p 1 + q 1 + q 4 ≤ 0) (hb : p 1 + q 2 + q 3 ≤ 0) (hc : p 0 + q 2 + q 4 ≤ 0)
    (hd : 0 ≤ p 3 + q 0 + q 3) (he : 0 ≤ p 3 + q 1 + q 2) (hf : 0 ≤ p 4 + q 0 + q 2) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  have hp₀ := hp (show (0:Fin 5) ≤ 1 by decide)
  have hp₁ := hp (show (1:Fin 5) ≤ 2 by decide)
  have hp₂ := hp (show (2:Fin 5) ≤ 3 by decide)
  have hp₃ := hp (show (3:Fin 5) ≤ 4 by decide)
  have hq₀ := hq (show (0:Fin 5) ≤ 1 by decide)
  have hq₁ := hq (show (1:Fin 5) ≤ 2 by decide)
  have hq₂ := hq (show (2:Fin 5) ≤ 3 by decide)
  have hq₃ := hq (show (3:Fin 5) ≤ 4 by decide)
  obtain ⟨l₀,hl⟩ := five_slope_end p q 0 1 (by decide) (fun i => hq (Fin.zero_le i)) h
  obtain ⟨u₄,hu⟩ := five_slope_end (-p) (-q) 4 3 (by decide)
    (fun i => neg_le_neg (hq (Fin.le_last i))) h'
  have l₁ := hl (by omega)
  have u₃ := hu (by simp; omega)
  simp only [Fin.sum_univ_five,Pi.neg_apply] at l₀ l₁ u₄ u₃
  have h₁ : p 0 = p 1 ∧ p 3 = p 4 := by omega
  have h₂ : q 0 = q 4 := by omega
  have h₃ : p 0 = p 4 := by omega
  exact ⟨fun i => le_antisymm ((hp (Fin.le_last i)).trans_eq h₃.symm) (hp (Fin.zero_le i)),
    fun i => le_antisymm ((hq (Fin.le_last i)).trans_eq h₂.symm) (hq (Fin.zero_le i))⟩

end SelmerRank.HigherRecord
