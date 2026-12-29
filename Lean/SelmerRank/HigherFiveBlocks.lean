import SelmerRank.HigherFiveRank

/-! The three low-weight obstructions for the ordered Cartan lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

section Field
variable {R : Type} [Field R]

theorem five_column_kernel (h₂ : (2:R) ≠ 0) (M : Matrix (Fin 5) (Fin 5) R)
    (h : M.transpose = -M) :
    ∃ z : Fin 5 → R, z ≠ 0 ∧ z 3 = 0 ∧ z 4 = 0 ∧ ∀ i : Fin 5, i ≤ 2 → (M *ᵥ z) i = 0 := by
  have h' (i j : Fin 5) : M j i = -M i j := congrArg (fun N => N i j) h
  have hd (i : Fin 5) : M i i = 0 ∨ 2 = (0:R) := by
    have e := h' i i
    have he : (2:R) * M i i = 0 := by linear_combination e
    exact (mul_eq_zero.mp he).symm
  by_cases hn : M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0
  · refine ⟨Pi.single 2 1,by simp,by simp,by simp,fun i hi => ?_⟩
    rw [mulVec_single_one]
    fin_cases i
    · exact hn.2.1
    · exact hn.2.2
    · exact (hd 2).resolve_right h₂
    · contradiction
    · contradiction
  let z : Fin 5 → R := ![M 1 2,-M 0 2,M 0 1,0,0]
  refine ⟨z,fun e => hn ⟨congrFun e 2,neg_eq_zero.mp (congrFun e 1),congrFun e 0⟩,rfl,rfl,?_⟩
  intro i hi
  fin_cases i
  · simp [mulVec,dotProduct,Fin.sum_univ_five,z,(hd 0).resolve_right h₂]
    ring
  · simp [mulVec,dotProduct,Fin.sum_univ_five,z,(hd 1).resolve_right h₂,h' 0 1]
    ring
  · simp [mulVec,dotProduct,Fin.sum_univ_five,z,(hd 2).resolve_right h₂,h' 0 2,h' 1 2]
    ring

  · contradiction
  · contradiction

theorem five_block_bounds (h₂ : (2:R) ≠ 0)
    (A : Fin 5 → Matrix (Fin 5) (Fin 5) R) (hs : ∀ r, (A r).transpose = -A r)
    (h : ∀ z : Fin 5 → R, z ≠ 0 → ∀ l m : (Fin 5 → R) →ₗ[R] R,
      (∀ t, l t = 0 → m t = 0 → (∑ r, t r • A r) *ᵥ z = 0) → False)
    (p q : Fin 5 → ℤ) (hp : Monotone p) (hq : Monotone q)
    (ha : ∀ r i j, p r + q i + q j < 0 → A r i j = 0) :
    0 ≤ p 3 + q 0 + q 3 ∧ 0 ≤ p 3 + q 1 + q 2 ∧ 0 ≤ p 4 + q 0 + q 2 := by
  let L (z : Fin 5 → R) (i : Fin 5) : (Fin 5 → R) →ₗ[R] R :=
    ∑ r, (A r *ᵥ z) i • LinearMap.proj r
  have he (z : Fin 5 → R) (i : Fin 5) (t : Fin 5 → R) :
      ((∑ r, t r • A r) *ᵥ z) i = L z i t := by
    simp [L,mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,
      Finset.mul_sum,mul_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hz (r i : Fin 5) : A r i i = 0 := by
    have e : A r i i = -A r i i := congrArg (fun M => M i i) (hs r)
    exact (mul_eq_zero.mp (show (2:R) * A r i i = 0 by linear_combination e)).resolve_left h₂
  refine ⟨?_,?_,?_⟩
  · by_contra! h₀
    let z : Fin 5 → R := Pi.single 0 1
    apply h z (by simp [z]) (LinearMap.proj 4) (L z 4)
    intro t ht hm
    funext i
    by_cases hi : i = 4
    · rw [hi,he]
      exact hm
    rw [show z = Pi.single 0 1 from rfl,mulVec_single_one]
    change (∑ r, t r • A r) i 0 = 0
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r = 4
    · rw [hr,show t 4 = 0 from ht,zero_mul]
    rw [ha r i 0 (by linarith [hp (show r ≤ 3 by omega),hq (show i ≤ 3 by omega)]),mul_zero]
  · by_contra! h₀
    obtain ⟨z,hz',h₃,h₄,hz''⟩ := five_column_kernel h₂ (A 4) (hs 4)
    apply h z hz' (L z 3) (L z 4)
    intro t ht hm
    funext i
    by_cases hi : i = 3
    · rw [hi,he]
      exact ht
    by_cases hj : i = 4
    · rw [hj,he]
      exact hm
    rw [he]
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r = 4
    · rw [hr,hz'' i (by omega),zero_mul]
    rw [mulVec,dotProduct]
    have hzero (j : Fin 5) (hj' : j ≤ 2) : A r i j = 0 := by
      by_cases heq : i = j
      · subst j
        exact hz r i
      rcases le_total i j with e|e
      · exact ha r i j (by linarith [hp (show r ≤ 3 by omega),hq (show i ≤ 1 by omega),hq (show j ≤ 2 by omega)])
      · exact ha r i j (by linarith [hp (show r ≤ 3 by omega),hq (show j ≤ 1 by omega),hq (show i ≤ 2 by omega)])
    simp [Fin.sum_univ_five,h₃,h₄,hzero 0 (by decide),hzero 1 (by decide),hzero 2 (by decide)]
  · by_contra! h₀
    let z : Fin 5 → R := Pi.single 0 1
    apply h z (by simp [z]) (L z 3) (L z 4)
    intro t ht hm
    funext i
    by_cases hi : i = 3
    · rw [hi,he]
      exact ht
    by_cases hj : i = 4
    · rw [hj,he]
      exact hm
    rw [show z = Pi.single 0 1 from rfl,mulVec_single_one]
    change (∑ r, t r • A r) i 0 = 0
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro r _
    rw [ha r i 0 (by linarith [hp (show r ≤ 4 by omega),hq (show i ≤ 2 by omega)]),mul_zero]

end Field


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "O" => LocalIntegers v
local notation "F" => LocalField v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue (LocalIntegers v)

theorem five_residue_blocks (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:k) ≠ 0) (x : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (p q : Fin 5 → ℤ) (hx : fiveEntryBound v ((O).subtype ∘ x) p q)
    (σ : Equiv.Perm (Fin 5)) (hp : Monotone (p ∘ σ)) (hq : Monotone (q ∘ σ)) :
    0 ≤ p (σ 3) + q (σ 0) + q (σ 3) ∧ 0 ≤ p (σ 3) + q (σ 1) + q (σ 2) ∧
      0 ≤ p (σ 4) + q (σ 0) + q (σ 2) := by
  apply five_block_bounds h₂
    (fun r => (pfaffianCoordinateMatrices (φ ∘ x) (σ r)).submatrix σ σ)
    _ (five_rank_reindex v hInv h₂ x hn ho σ) (p ∘ σ) (q ∘ σ) hp hq
  · intro r i j h
    rw [submatrix_apply,show pfaffianCoordinateMatrices (φ ∘ x) (σ r) = _ from
      pfaffianCoordinateMatrices_map x φ _,Matrix.map_apply,IsLocalRing.residue_eq_zero_iff,
      ←localResidueIdeal_one,mem_localResidueIdeal]
    have he := hx (σ r) (σ i) (σ j)
    rw [show pfaffianCoordinateMatrices ((O).subtype ∘ x) (σ r) = _ from
      pfaffianCoordinateMatrices_map x (O).subtype _,Matrix.map_apply] at he
    refine he.trans ?_
    rw [residueThreshold,WithZero.exp_le_exp]
    change p (σ r) + q (σ i) + q (σ j) < 0 at h
    omega
  · intro r
    rw [transpose_submatrix,pfaffianCoordinateMatrices_skew]
    rfl


theorem five_cartan_lists (hInv : FisherPfaffianRelativeInvariantInput)
    (h₂ : (2:k) ≠ 0) (x y : Fin 50 → O)
    (hn : pfaffianDiscriminant x ≠ 0) (ho : localNatOrder v (pfaffianDiscriminant x) ≤ 1)
    (hn' : pfaffianDiscriminant y ≠ 0) (ho' : localNatOrder v (pfaffianDiscriminant y) ≤ 1)
    (p q : Fin 5 → ℤ) (hp : Monotone p) (hq : Monotone q)
    (hd : (∑ i, p i) + 2 * (∑ i, q i) = 0)
    (hx : fiveEntryBound v ((O).subtype ∘ x) p q)
    (hy : fiveEntryBound v ((O).subtype ∘ y) (-p) (-q)) :
    (∀ i, p i = p 0) ∧ (∀ i, q i = q 0) := by
  have hd' : (∑ i, (-p) i) + 2 * (∑ i, (-q) i) = 0 := by
    simp only [Pi.neg_apply,Finset.sum_neg_distrib]
    omega
  obtain ⟨ha,hb,hc⟩ := five_residue_blocks v hInv h₂ x hn ho p q hx (Equiv.refl _) hp hq
  obtain ⟨hd₁,hd₂,hd₃⟩ := five_residue_blocks v hInv h₂ y hn' ho' (-p) (-q) hy Fin.revPerm
    (fun _ _ h => neg_le_neg (hp (Fin.rev_le_rev.mpr h)))
    (fun _ _ h => neg_le_neg (hq (Fin.rev_le_rev.mpr h)))
  change 0 ≤ -p 1 + -q 4 + -q 1 at hd₁
  change 0 ≤ -p 1 + -q 3 + -q 2 at hd₂
  change 0 ≤ -p 0 + -q 4 + -q 2 at hd₃
  exact five_cartan_constant p q hp hq (five_slope v x p q hx hd hn ho)
    (five_slope v y (-p) (-q) hy hd' hn' ho') (by omega) (by omega) (by omega) ha hb hc

end SelmerRank.HigherRecord
