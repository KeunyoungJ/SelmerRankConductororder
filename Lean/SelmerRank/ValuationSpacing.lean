import SelmerRank.ResiduePacking
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- A normalized valuation on nonzero elements integral at v. -/
def integralOrder (v : FinitePrime K) (t : K) : ℕ := (coeffOrder v t).toNat

theorem valuation_eq_integralOrder (v : FinitePrime K) {t : K} (ht : t ≠ 0)
    (hi : v.valuation K t ≤ 1) :
    v.valuation K t = WithZero.exp (-(integralOrder v t : ℤ)) := by
  rw [valuation_eq_exp_coeffOrder v ht] at hi ⊢
  rw [← WithZero.exp_zero,WithZero.exp_le_exp] at hi
  congr 2
  exact (Int.toNat_of_nonneg (by omega)).symm

private theorem residue_precision {q B : ℝ} (hq : 1 < q) (hB : 0 < B) (hB' : B ≤ 1) :
    ∃ a : ℕ, q ^ (-(a:ℤ)) < B ∧ q^a ≤ q/B := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/B) hq
  have hex : ∃ a : ℕ, q ^ (-(a:ℤ)) < B := by
    refine ⟨m,?_⟩
    rw [zpow_neg,zpow_natCast,inv_lt_comm₀ (by positivity) hB,← one_div]
    exact hm
  let a := Nat.find hex
  have ha : a ≠ 0 := fun he => by
    have h := Nat.find_spec hex
    change q ^ (-(a:ℤ)) < B at h
    rw [he,Nat.cast_zero,neg_zero,zpow_zero] at h
    linarith
  obtain ⟨b,he⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hb : b < Nat.find hex := by change b < a; omega
  have hn := le_of_not_gt (Nat.find_min hex hb)
  rw [zpow_neg,zpow_natCast,le_inv_comm₀ hB (by positivity),← one_div] at hn
  refine ⟨b+1,?_,?_⟩
  · rw [← Nat.succ_eq_add_one,← he]
    exact Nat.find_spec hex
  · rw [pow_succ,div_eq_mul_inv,← one_div,mul_comm]
    exact mul_le_mul_of_nonneg_left hn (zero_le_one.trans hq.le)

/-- Packing on one chart, with geometric saving over valuation shells.
The input is precisely the normalized separation inequality on tuples
outside the exceptional polynomial. -/
theorem valuation_packing (v : FinitePrime K) {n : ℕ} (hn : 0 < n)
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0)
    (S : Finset K) (t : K → K)
    (ht : ∀ x ∈ S, t x ≠ 0 ∧ v.valuation K (t x) ≤ 1)
    {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hsep : ∀ x : Fin n → K, (∀ i, x i ∈ S) → MvPolynomial.eval x f ≠ 0 →
      ∀ k : ℕ, (∀ i, k ≤ integralOrder v (t (x i))) →
        (∃ i, integralOrder v (t (x i)) = k) →
        ∃ i j, A * primeNorm v ^ ((k:ℝ)*r) ≤
          primeNorm v ^ k * FinitePlace.mk v (t (x i)-t (x j))) :
    (S.card : ℝ) ≤ f.totalDegree * (1 + (primeNorm v / A) *
      (∑' k : ℕ, (primeNorm v ^ (-r))^k)) := by
  let q := primeNorm v
  have hq : 1 < q := primeNorm_gt_one v
  have hqp : 0 < q := zero_lt_one.trans hq
  let ord (u : K) := integralOrder v (t u)
  let B (k : ℕ) : ℝ := A*q^((k:ℝ)*r)
  have hB (k : ℕ) : 0 < B k := mul_pos hA (Real.rpow_pos_of_pos hqp _)
  let high := S.filter (fun u => 1 < B (ord u))
  let low := S.filter (fun u => ¬ 1 < B (ord u))
  have hhigh : high.card ≤ f.totalDegree := by
    apply polynomial_grid_card hf
    intro x hx
    have hx' (i : Fin n) : x i ∈ S ∧ 1 < B (ord (x i)) := Finset.mem_filter.mp (hx i)
    by_contra hne
    let : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
      (fun j => ord (x j)) Finset.univ_nonempty
    let k := ord (x i)
    have hk (j : Fin n) : k ≤ ord (x j) := hi j (Finset.mem_univ _)
    obtain ⟨a,b,hab⟩ := hsep x (fun j => (hx' j).1) hne k hk ⟨i,rfl⟩
    have hv (j : Fin n) : v.valuation K (t (x j)) ≤ WithZero.exp (-(k:ℤ)) := by
      rw [valuation_eq_integralOrder v (ht _ (hx' j).1).1 (ht _ (hx' j).1).2,
        WithZero.exp_le_exp]
      exact neg_le_neg (by exact_mod_cast hk j)
    have hd := finitePlace_le_pow_of_valuation_le v _ (k:ℤ)
      ((v.valuation K).map_sub_le (hv a) (hv b))
    have he : q^k * FinitePlace.mk v (t (x a)-t (x b)) ≤ 1 := by
      calc
        _ ≤ q^k * q^(-(k:ℤ)) := mul_le_mul_of_nonneg_left hd (by positivity)
        _ = 1 := by rw [zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero _ hqp.ne')]
    exact (hx' i).2.not_ge (hab.trans he)
  obtain ⟨π,hπ⟩ := uniformizer_ord_exists v
  have hπ' : coeffOrder v (π:K) = 1 := (coeffOrder_unit v π).trans hπ
  have hlow (k : ℕ) (hk : k ∈ low.image ord) :
      ((low.filter (fun u => ord u = k)).card : ℝ) ≤ f.totalDegree*(q/B k) := by
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp hk
    have hBk : B k ≤ 1 := by
      rw [← hu']
      exact le_of_not_gt (Finset.mem_filter.mp hu).2
    obtain ⟨a,ha,ha'⟩ := residue_precision hq (hB k) hBk
    let T := low.filter (fun u => ord u = k)
    have hT (u : K) (hu : u ∈ T) : u ∈ S ∧ ord u = k :=
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,(Finset.mem_filter.mp hu).2⟩
    let t' (u : K) := t u / (π:K)^k
    have hval (u : K) (hu : u ∈ T) : v.valuation K (t' u) ≤ 1 := by
      rw [valuation_eq_exp_coeffOrder v (div_ne_zero (ht _ (hT u hu).1).1 (pow_ne_zero _ π.ne_zero)),
        coeffOrder_div v (ht _ (hT u hu).1).1 (pow_ne_zero _ π.ne_zero),coeffOrder_pow v π.ne_zero,hπ']
      have h := valuation_eq_integralOrder v (ht _ (hT u hu).1).1 (ht _ (hT u hu).1).2
      rw [valuation_eq_exp_coeffOrder v (ht _ (hT u hu).1).1] at h
      have he := WithZero.exp_injective h
      change -coeffOrder v (t u) = -(ord u : ℤ) at he
      rw [(hT u hu).2] at he
      rw [show coeffOrder v (t u) = k by omega,mul_one,sub_self,neg_zero,WithZero.exp_zero]
    have hcard := shell_card_le v hf T t' hval a (by
      intro x hx hh
      by_contra hne
      let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      obtain ⟨i,j,hij⟩ := hsep x (fun i => (hT _ (hx i)).1) hne k
        (fun i => ((hT _ (hx i)).2).ge) ⟨⟨0,hn⟩,(hT _ (hx ⟨0,hn⟩)).2⟩
      have hp : v.valuation K ((π:K)^k) = WithZero.exp (-(k:ℤ)) := by
        rw [valuation_eq_exp_coeffOrder v (pow_ne_zero _ π.ne_zero),coeffOrder_pow v π.ne_zero,hπ',mul_one]
      have h := hh i j
      have hmul : (t' (x i)-t' (x j)) * (π:K)^k = t (x i)-t (x j) := by
        dsimp [t']
        rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ π.ne_zero),div_mul_cancel₀ _ (pow_ne_zero _ π.ne_zero)]
      have hdist : v.valuation K (t (x i)-t (x j)) ≤ WithZero.exp (-(k:ℤ)-(a:ℤ)) := by
        rw [← hmul,map_mul,hp,show -(k:ℤ)-(a:ℤ) = -(a:ℤ)+ -(k:ℤ) by ring,WithZero.exp_add]
        exact mul_le_mul_of_nonneg_right h zero_le
      have hnorm := finitePlace_le_pow_of_valuation_le v _ ((k:ℤ)+(a:ℤ)) (by convert hdist using 2; ring)
      have he : q^k * FinitePlace.mk v (t (x i)-t (x j)) ≤ q ^ (-(a:ℤ)) := by
        calc
          _ ≤ q^k * q^(-((k:ℤ)+(a:ℤ))) := mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = _ := by rw [neg_add,zpow_add₀ hqp.ne',zpow_neg (n := (k:ℤ)),zpow_natCast,← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hqp.ne'),one_mul]
      exact ha.not_ge (hij.trans he))
    have hcast : (T.card : ℝ) ≤ (f.totalDegree : ℝ)*q^a := by
      unfold q primeNorm
      exact_mod_cast hcard
    exact hcast.trans (mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg _))
  have hgeo : Summable (fun k : ℕ => (q^(-r))^k) :=
    summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hr))
  have hsum : (low.card : ℝ) ≤ f.totalDegree * (q/A) * (∑' k : ℕ, (q^(-r))^k) := by
    have hcard := Finset.sum_card_fiberwise_eq_card_filter low (low.image ord) ord
    rw [show low.filter (fun u => ord u ∈ low.image ord) = low from
      Finset.filter_true_of_mem (fun _ hu => Finset.mem_image_of_mem _ hu)] at hcard
    rw [← hcard,Nat.cast_sum]
    calc
      _ ≤ ∑ k ∈ low.image ord, (f.totalDegree : ℝ)*(q/B k) := Finset.sum_le_sum hlow
      _ = (f.totalDegree : ℝ)*(q/A)*(∑ k ∈ low.image ord, (q^(-r))^k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [B]
        rw [← Real.rpow_mul_natCast hqp.le,show -r*(k:ℝ) = -((k:ℝ)*r) by ring,
          Real.rpow_neg hqp.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hgeo.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => 1 < B (ord u))
  change high.card + low.card = S.card at hsplit
  rw [← hsplit,Nat.cast_add]
  calc
    _ ≤ (f.totalDegree : ℝ) + f.totalDegree*(q/A)*(∑' k : ℕ, (q^(-r))^k) :=
      add_le_add (Nat.cast_le.mpr hhigh) hsum
    _ = _ := by ring

end SelmerRank
