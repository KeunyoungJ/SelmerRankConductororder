import SelmerRank.ConductorProduct
import Mathlib.NumberTheory.Height.NumberField

/-!
H, prop:moment. Work with the relative number-field height, and keep the
finite set of primes with primitive minimum at least six. This set records
the twist parity at each prime without choosing ideal class representatives.
-/

set_option autoImplicit false
noncomputable section
open Filter IsDedekindDomain
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- The valuation map has a fixed kernel. The estimate will also be used
with n = 4 and 6 for the two exceptional axes. -/
theorem powerSelmer_card_le (S : Finset (FinitePrime K)) (n : ℕ) (hn : 0 < n) :
    Nat.card (selmerGroup (K := K) (S := (S : Set (FinitePrime K))) (n := n)) ≤
      Nat.card (selmerGroup (K := K) (S := (∅ : Set (FinitePrime K))) (n := n)) * n ^ S.card := by
  let U := selmerGroup (K := K) (S := (S : Set (FinitePrime K))) (n := n)
  let V := selmerGroup (K := K) (S := (∅ : Set (FinitePrime K))) (n := n)
  let f := selmerGroup.valuation (K := K) (S := (S : Set (FinitePrime K))) (n := n)
  let : NeZero n := ⟨hn.ne'⟩
  have hker : Nat.card f.ker = Nat.card V := by
    rw [show f.ker = V.subgroupOf U from selmerGroup.valuation_ker_eq]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show V ≤ U from selmerGroup.monotone (Set.empty_subset _))).toEquiv
  have hidx : f.ker.index ≤ n ^ S.card := by
    rw [Subgroup.index_ker]
    apply (Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective).trans
    rw [Nat.card_fun]
    change Nat.card (ZMod n) ^ Nat.card (↥S) ≤ _
    simp [Nat.card_eq_fintype_card, ZMod.card]
  change Nat.card U ≤ Nat.card V * _
  rw [← f.ker.card_mul_index, hker]
  exact Nat.mul_le_mul_left _ hidx

def pairRatio (p : Pair K) : K := p.val.1^3 / p.val.2^2

omit [NumberField K] in
theorem pairRatio_twistPair (d : Kˣ) (p : Pair K) : pairRatio (twistPair d p) = pairRatio p := by
  simp only [pairRatio, twistPair, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 d.ne_zero)

def classRatio : IsoClass K → K :=
  Quotient.lift pairRatio (by
    intro p q h
    obtain ⟨u,rfl⟩ := scale_eq_twistPair h
    exact (pairRatio_twistPair _ _).symm)

def markedRatio (E : IsoClass K) : K := (-4/27) * classRatio E

theorem markedRatio_regular (E : IsoClass K) (he : regularClass E = true) :
    markedRatio E ≠ 0 ∧ markedRatio E ≠ 1 := by
  induction E using Quotient.inductionOn with
  | _ p =>
    obtain ⟨ha,hb⟩ : p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 := of_decide_eq_true he
    change (-4/27 : K) * (p.val.1^3 / p.val.2^2) ≠ 0 ∧
      (-4/27 : K) * (p.val.1^3 / p.val.2^2) ≠ 1
    constructor
    · exact mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
    · intro h
      field_simp at h
      apply p.property
      linear_combination -h

theorem twist_of_markedRatio_eq {E E' : IsoClass K} (he : regularClass E = true)
    (he' : regularClass E' = true) (hu : markedRatio E = markedRatio E') :
    ∃ d : Kˣ, twist (squareClass d) E = E' := by
  induction E using Quotient.inductionOn with
  | _ p =>
    induction E' using Quotient.inductionOn with
    | _ q =>
      obtain ⟨ha,hb⟩ : p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 := of_decide_eq_true he
      obtain ⟨hc,hd⟩ : q.val.1 ≠ 0 ∧ q.val.2 ≠ 0 := of_decide_eq_true he'
      have h : p.val.1^3 / p.val.2^2 = q.val.1^3 / q.val.2^2 :=
        mul_left_cancel₀ (show (-4/27 : K) ≠ 0 by norm_num) hu
      have hr := (div_eq_div_iff (pow_ne_zero _ hb) (pow_ne_zero _ hd)).mp h
      let d := Units.mk0 (q.val.2 * p.val.1 / (q.val.1 * p.val.2))
        (div_ne_zero (mul_ne_zero hd ha) (mul_ne_zero hc hb))
      have h₂ : (d : K)^2*p.val.1 = q.val.1 := by
        simp only [d, Units.val_mk0]
        field_simp
        linear_combination hr
      have h₃ : (d : K)^3*p.val.2 = q.val.2 := by
        rw [pow_succ, mul_assoc, show (d : K)*p.val.2 = (p.val.1*q.val.2)/q.val.1 by
          simp only [d, Units.val_mk0]; field_simp]
        rw [← mul_div_assoc, ← mul_assoc, h₂]
        field_simp
      refine ⟨d,?_⟩
      rw [twist_pair_mk]
      congr 1
      exact Subtype.ext (Prod.ext h₂ h₃)

theorem primitiveMin_range (v : FinitePrime K) (E : IsoClass K) :
    0 ≤ primitiveMin v E ∧ primitiveMin v E < 12 := by
  induction E using Quotient.inductionOn with
  | _ p =>
    change 0 ≤ weightedOrder v p % 12 ∧ weightedOrder v p % 12 < 12
    omega

def minSupport (E : IsoClass K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp ((primitiveOrders_cofinite E).mono fun _ h => h.1)).toFinset

@[simp] theorem mem_minSupport (E : IsoClass K) (v : FinitePrime K) :
    v ∈ minSupport E ↔ primitiveMin v E ≠ 0 := Set.Finite.mem_toFinset _

/-- Projective height of [A³ : B²] times the finite correction.
See `correctedHeight_eq_orders` for the height comparison. -/
def correctedHeight (E : IsoClass K) : ℝ :=
  Height.mulHeight₁ (classRatio E) * ∏ v ∈ minSupport E, primeNorm v ^ (primitiveMin v E).toNat

theorem correctedHeight_one_le (E : IsoClass K) : 1 ≤ correctedHeight E :=
  one_le_mul_of_one_le_of_one_le (Height.one_le_mulHeight₁ _)
    (Finset.one_le_prod₀ fun v _ => one_le_pow₀ (primeNorm_one_le v))

/-- The squarefree factor t of H prop:moment, represented by its support. -/
def twistSupport (E : IsoClass K) : Finset (FinitePrime K) :=
  (minSupport E).filter fun v => 6 ≤ primitiveMin v E

@[simp] theorem mem_twistSupport (E : IsoClass K) (v : FinitePrime K) :
    v ∈ twistSupport E ↔ 6 ≤ primitiveMin v E := by
  simp only [twistSupport, Finset.mem_filter, mem_minSupport]
  omega

theorem twistSupport_parity (E : IsoClass K) (d : Kˣ) (v : FinitePrime K) :
    (v ∈ twistSupport (twist (squareClass d) E) ↔ v ∈ twistSupport E) ↔
      (2 : ℤ) ∣ ordPrime K v d := by
  have := primitiveMin_range v E
  rw [mem_twistSupport, mem_twistSupport, primitiveMin_twist]
  omega

/-- A fiber with fixed u and fixed support away from S lies in a single
K(S,2)-orbit. S may depend on u. -/
theorem regular_fiber_card_le (hfin : SquareSelmerFiniteness K) (S : Finset (FinitePrime K))
    (T : Finset (IsoClass K)) (hreg : ∀ E ∈ T, regularClass E = true)
    (hkey : ∀ E ∈ T, ∀ E' ∈ T, markedRatio E = markedRatio E' ∧
      twistSupport E \ S = twistSupport E' \ S) :
    T.card ≤ Nat.card (selmerGroup (K := K) (S := (∅ : Set (FinitePrime K))) (n := 2)) *
      2 ^ S.card := by
  rcases T.eq_empty_or_nonempty with ht|⟨E,hE⟩
  · simp [ht]
  let Γ : FiniteTwistGroup K :=
    ⟨selmerGroup (K := K) (S := (S : Set (FinitePrime K))) (n := 2), hfin _ S.finite_toSet⟩
  have hs : (T : Set (IsoClass K)) ⊆ {E' | restrictedOrbit Γ.val E = restrictedOrbit Γ.val E'} := by
    intro E' hE'
    obtain ⟨hu,ht⟩ := hkey E hE E' hE'
    obtain ⟨d,hd⟩ := twist_of_markedRatio_eq (hreg E hE) (hreg E' hE') hu
    have hmem : squareClass d ∈ Γ.val := by
      intro v hv
      apply (valuation_mod_two_eq_one_iff K v d).mpr
      rw [← twistSupport_parity, hd]
      have hm := Finset.ext_iff.mp ht v
      simpa [Finset.mem_sdiff, show v ∉ S from hv] using hm.symm
    exact (restrictedOrbit_iff_twist Γ.val E E').mpr ⟨⟨_,hmem⟩,hd⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hs (restrictedOrbit_finite Γ E)).trans
    ((finiteOrbit_card_le Γ E).trans (powerSelmer_card_le S 2 (by decide)))

theorem WildExponents.finiteCutoffs_of_correctedHeight (W : WildExponents K)
    (negative : IsoClass K → Bool) {s : ℝ} (hs : 1 < s)
    (hMoment : Summable (heightMoment (W.family negative) correctedHeight s))
    (hAxes : ∀ X, (axisSet (W.family negative) X).Finite) :
    FiniteCutoffs (W.family negative) :=
  finiteCutoffs_of_moment _ _ s (zero_lt_one.trans hs) correctedHeight_one_le
    W.candidateNorm_pos hMoment hAxes

end SelmerRank
