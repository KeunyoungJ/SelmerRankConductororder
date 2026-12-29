import SelmerRank.QuarticCosetProductBound
import SelmerRank.RepresentationBadCosetProduct

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem const_pow_primeSet_small_exponent (M : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ S : Finset (FinitePrime K),(M:ℝ)^S.card≤C*(primeSetNorm S)^ε := by
  let k := M+1
  have hk : 0<k := by simp [k]
  have hm : M≤3^k := by
    have h (n : ℕ) : n+1≤3^n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        exact (show n+1+1≤(n+1)*3 by omega).trans (Nat.mul_le_mul_right 3 ih)
    exact (Nat.le_succ M).trans ((h M).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ M)))
  obtain ⟨C,hC,h⟩ := three_pow_primeSet_small_exponent (K:=K) (ε/k) (by positivity)
  refine ⟨C^k,by positivity,fun S=>?_⟩
  calc
    _ ≤ ((3:ℝ)^k)^S.card := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _
    _ = ((3:ℝ)^S.card)^k := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (C*(primeSetNorm S)^(ε/k))^k := pow_le_pow_left₀ (by positivity) (h S) _
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (primeSetNorm_pos S).le]
      congr 2
      field_simp

/-- Combine the actual bad-prime tuple count with a uniform bound on
the admissible smooth-arrival cosets at each remaining prime.
The constants depend only on the local bound and ε. -/
theorem representationCosetProduct_bound (M C : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ A : ℝ,0<A ∧ ∀ (B T : Finset (FinitePrime K)) (_hBT : Disjoint B T)
      (S : FinitePrime K→Type) (L Z : ℝ),
      0≤L→primeSetNorm T≤Z→
      (∀ v∈B∪T,Finite (S v))→
      (Nat.card (∀ v : B,S v.val):ℝ)≤L^C→
      (∀ v∈T,Nat.card (S v)≤M)→
      Finite (∀ v : ↥(B∪T),S v.val) ∧
        (Nat.card (∀ v : ↥(B∪T),S v.val):ℝ)≤A*L^C*Z^ε := by
  obtain ⟨A,hA,h⟩ := const_pow_primeSet_small_exponent (K:=K) M ε he
  refine ⟨A,hA,?_⟩
  intro B T hBT S L Z hL hZ hfin hBad hSmooth
  let (v : ↥(B∪T)) : Finite (S v.val) := hfin v.val v.property
  let (v : B) : Finite (S v.val) := hfin v.val (Finset.mem_union_left _ v.property)
  let (v : T) : Finite (S v.val) := hfin v.val (Finset.mem_union_right _ v.property)
  refine ⟨inferInstance,?_⟩
  have hB : (∏ v∈B,(Nat.card (S v):ℝ))≤L^C := by
    rw [Nat.card_pi,Nat.cast_prod] at hBad
    rw [← Finset.prod_attach B (fun v=>(Nat.card (S v):ℝ))]
    exact hBad
  have hT : (∏ v∈T,(Nat.card (S v):ℝ))≤A*Z^ε := by
    calc
      _ ≤ (M:ℝ)^T.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _=>by positivity) (fun v hv=>by exact_mod_cast hSmooth v hv)
      _ ≤ A*(primeSetNorm T)^ε := h T
      _ ≤ A*Z^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (primeSetNorm_pos T).le hZ he.le) hA.le
  rw [Nat.card_pi,Nat.cast_prod]
  change (∏ v ∈ (B∪T).attach,(Nat.card (S v.val):ℝ))≤_
  rw [Finset.prod_attach (B∪T) (fun v=>(Nat.card (S v):ℝ)),Finset.prod_union hBT]
  calc
    _ ≤ L^C*(A*Z^ε) := mul_le_mul hB hT (by positivity) (by positivity)
    _ = _ := by ring

end SelmerRank
