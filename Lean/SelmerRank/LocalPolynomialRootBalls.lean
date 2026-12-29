import SelmerRank.LocalDensityBounds
import SelmerRank.LocalOrdersDensity
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false
noncomputable section
open Polynomial MeasureTheory
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem distinctResidues_valuation_lower (k : ℕ) (hk : 0 < k) (x y : LocalIntegers v)
    (h : Ideal.Quotient.mk (localResidueIdeal v k) x ≠ Ideal.Quotient.mk _ y) :
    residueThreshold (k-1) ≤ localValuation v ((x:LocalField v)-y) := by
  have hn : x-y ≠ 0 := by
    intro he
    apply h
    exact congrArg (Ideal.Quotient.mk _) (sub_eq_zero.mp he)
  have hv : ¬ k ≤ localNatOrder v (x-y) := fun hh =>
    h (Ideal.Quotient.eq.mpr ((localResidueIdeal_iff v k (x-y)).mpr (Or.inr hh)))
  change residueThreshold (k-1) ≤ localValuation v ((x-y : LocalIntegers v):LocalField v)
  rw [localNatOrder_val v _ hn]
  exact residueThreshold_antitone (by omega)

/-- If d+1 integral points are distinct modulo π^k, a polynomial of
degree d cannot have all their values too divisible compared with its
leading coefficient. This uses Lagrange interpolation over the field. -/
theorem polynomial_rootBalls_impossible (P : Polynomial (LocalField v))
    (d j t k : ℕ) (hk : 0 < k) (hD : P.natDegree = d)
    (hLC : localValuation v P.leadingCoeff = residueThreshold t)
    (hjk : t+1+d*(k-1) ≤ j) (x : Fin (d+1) → LocalIntegers v)
    (hres : Function.Injective (fun i => Ideal.Quotient.mk (localResidueIdeal v k) (x i)))
    (hroot : ∀ i, localValuation v (P.eval (x i)) ≤ residueThreshold j) : False := by
  let u : Fin (d+1) → LocalField v := fun i => x i
  let s : Finset (Fin (d+1)) := Finset.univ
  have hu : Set.InjOn u s := by
    intro a ha b hb hab
    apply hres
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hab)
  have hd : P.degree < s.card := by
    rw [Finset.card_univ,Fintype.card_fin,← hD]
    exact P.degree_le_natDegree.trans_lt (by norm_cast; omega)
  have hcoeff := Lagrange.coeff_eq_sum hu hd
  have hs : s.card-1 = d := by simp [s]
  rw [hs] at hcoeff
  have hc : P.leadingCoeff = P.coeff d := by rw [Polynomial.leadingCoeff,hD]
  rw [← hc] at hcoeff
  have hterm (i : Fin (d+1)) (hi : i ∈ s) :
      localValuation v (P.eval (u i) / ∏ a ∈ s.erase i, (u i-u a)) ≤ residueThreshold (t+1) := by
    have hb (a : Fin (d+1)) (ha : a ∈ s.erase i) :
        residueThreshold (k-1) ≤ localValuation v (u i-u a) :=
      distinctResidues_valuation_lower v k hk (x i) (x a) (fun h => (Finset.mem_erase.mp ha).1 (hres h).symm)
    have hval : residueThreshold (d*(k-1)) ≤
        localValuation v (∏ a ∈ s.erase i, (u i-u a)) := by
      have he := Finset.prod_le_prod hb
      rw [Finset.prod_const,Finset.card_erase_of_mem hi,hs,residueThreshold_pow] at he
      rw [map_prod]
      exact he
    have hp : 0 < localValuation v (∏ a ∈ s.erase i, (u i-u a)) :=
      (zero_lt_iff.mpr WithZero.exp_ne_zero).trans_le hval
    rw [map_div₀,div_le_iff₀ hp]
    calc
      _ ≤ residueThreshold j := hroot i
      _ ≤ residueThreshold ((t+1)+d*(k-1)) := residueThreshold_antitone hjk
      _ = residueThreshold (t+1)*residueThreshold (d*(k-1)) := (residueThreshold_mul _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hval zero_le
  have hsum := (localValuation v).map_sum_le hterm
  rw [← hcoeff,hLC,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hsum
  omega

def rootResidueImage (P : Polynomial (LocalField v)) (j k : ℕ) :
    Set (LocalIntegers v ⧸ localResidueIdeal v k) :=
  (Ideal.Quotient.mk (localResidueIdeal v k)) ''
    {x : LocalIntegers v | localValuation v (P.eval x) ≤ residueThreshold j}

theorem rootResidueImage_card (P : Polynomial (LocalField v)) (d j t k : ℕ) (hk : 0 < k)
    (hD : P.natDegree = d) (hLC : localValuation v P.leadingCoeff = residueThreshold t)
    (hjk : t+1+d*(k-1) ≤ j) :
    Nat.card (rootResidueImage v P j k) ≤ d := by
  let : Finite (LocalIntegers v ⧸ localResidueIdeal v k) := localResidueQuotient_finite v k
  let : Fintype (rootResidueImage v P j k) := Fintype.ofFinite _
  by_contra! he
  have hc : Fintype.card (Fin (d+1)) ≤ Fintype.card (rootResidueImage v P j k) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  choose x hx hq using fun i : Fin (d+1) => (f i).property
  apply polynomial_rootBalls_impossible v P d j t k hk hD hLC hjk x _ hx
  intro a b hab
  apply f.injective
  apply Subtype.ext
  exact (hq a).symm.trans (hab.trans (hq b))

theorem polynomial_rootBalls_mass (P : Polynomial (LocalField v)) (d j t k : ℕ) (hk : 0 < k)
    (hD : P.natDegree = d) (hLC : localValuation v P.leadingCoeff = residueThreshold t)
    (hjk : t+1+d*(k-1) ≤ j) :
    (localHaar v).real {x : LocalIntegers v | localValuation v (P.eval x) ≤ residueThreshold j} ≤
      d / primeNorm v^k := by
  let : Finite (LocalIntegers v ⧸ localResidueIdeal v k) := localResidueQuotient_finite v k
  let S := (Set.toFinite (rootResidueImage v P j k)).toFinset
  let f := fun q : LocalIntegers v ⧸ localResidueIdeal v k =>
    (Ideal.Quotient.mk (localResidueIdeal v k)) ⁻¹' {q}
  have hS : {x : LocalIntegers v | localValuation v (P.eval x) ≤ residueThreshold j} ⊆ ⋃ q ∈ S, f q := by
    intro x hx
    apply Set.mem_iUnion₂.mpr
    exact ⟨Ideal.Quotient.mk _ x,(Set.toFinite (rootResidueImage v P j k)).mem_toFinset.mpr ⟨x,hx,rfl⟩,rfl⟩
  have hcard : S.card ≤ d := by
    dsimp [S]
    rw [← Set.ncard_eq_toFinset_card (rootResidueImage v P j k) (Set.toFinite _),Set.ncard_def]
    exact rootResidueImage_card v P d j t k hk hD hLC hjk
  calc
    _ ≤ (localHaar v).real (⋃ q ∈ S, f q) := measureReal_mono (μ:=localHaar v) hS (measure_ne_top _ _)
    _ ≤ ∑ q ∈ S, (localHaar v).real (f q) := measureReal_biUnion_finset_le S f
    _ = S.card/primeNorm v^k := by
      simp only [f,localResidue_fiber_mass,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (primeNorm_pos v).le _)

end SelmerRank
