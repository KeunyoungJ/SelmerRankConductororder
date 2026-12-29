import SelmerRank.PrimaryFiniteLayers

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {G : Type} [AddCommGroup G]

def hasAllPrimeLifts (p : ℕ) (x : G) : Prop :=
  ∀ n : ℕ, ∃ y : G, p^n • y = x

theorem primeLift_of_le (p : ℕ) {x : G} {a b : ℕ} (hab : a ≤ b)
    (h : ∃ y : G, p^b • y = x) : ∃ y : G, p^a • y = x := by
  obtain ⟨y,hy⟩ := h
  refine ⟨p^(b-a) • y,?_⟩
  rw [← mul_nsmul,← pow_add,show b-a+a = b by omega,hy]

theorem finite_candidate_allPrimeLifts {T : Type} [Finite T] (p : ℕ) (f : T → G)
    (h : ∀ n : ℕ, ∃ t : T, ∃ y : G, p^n • y = f t) :
    ∃ t : T, hasAllPrimeLifts p (f t) := by
  by_contra! hn
  have hh (t : T) : ∃ n : ℕ, ∀ y : G, p^n • y ≠ f t := by
    simpa only [hasAllPrimeLifts,not_forall,not_exists] using hn t
  choose n hbad using hh
  let := Fintype.ofFinite T
  let N := ∑ t : T, n t
  obtain ⟨t,y,hy⟩ := h N
  have ht : n t ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  obtain ⟨z,hz⟩ := primeLift_of_le p ht ⟨y,hy⟩
  exact hbad t z hz

theorem finite_prime_fiber (p : ℕ) [Finite (killedSubgroup G p)] (x : G) :
    Finite {y : G // p • y = x} := by
  by_cases h : Nonempty {y : G // p • y = x}
  · let y₀ := Classical.choice h
    let f : {y : G // p • y = x} → killedSubgroup G p := fun y => ⟨y.val-y₀.val,by
      change p • (y.val-y₀.val) = 0
      rw [nsmul_sub,y.property,y₀.property,sub_self]⟩
    exact Finite.of_injective f (fun y z he => Subtype.ext (by have hh := congrArg Subtype.val he; change y.val-y₀.val=z.val-y₀.val at hh; exact (sub_left_inj.mp hh)))
  · let : IsEmpty {y : G // p • y = x} := not_nonempty_iff.mp h
    infer_instance

theorem hasAllPrimeLifts_lift (p : ℕ) [Finite (killedSubgroup G p)] {x : G}
    (hx : hasAllPrimeLifts p x) :
    ∃ y : G, p • y = x ∧ hasAllPrimeLifts p y := by
  let T := {y : G // p • y = x}
  let : Finite T := finite_prime_fiber p x
  obtain ⟨t,ht⟩ := finite_candidate_allPrimeLifts p (fun y : T => y.val) (by
    intro n
    obtain ⟨z,hz⟩ := hx (n+1)
    refine ⟨⟨p^n • z,?_⟩,z,rfl⟩
    rw [← mul_nsmul,← pow_succ,hz])
  exact ⟨t.val,t.property,ht⟩

theorem nonzero_deep_prime_torsion (p : ℕ) [Finite (killedSubgroup G p)]
    (hprimary : ∀ x : G, ∃ a : ℕ, p^a • x = 0)
    (hunbounded : ∀ a : ℕ, ∃ x : G, p^a • x ≠ 0) :
    ∃ x : G, x ≠ 0 ∧ p • x = 0 ∧ hasAllPrimeLifts p x := by
  let T := {x : killedSubgroup G p // x.val ≠ 0}
  have h (n : ℕ) : ∃ x : T, ∃ y : G, p^n • y = x.val.val := by
    obtain ⟨z,hz⟩ := hunbounded n
    let b := Nat.find (hprimary z)
    have hb : p^b • z = 0 := Nat.find_spec (hprimary z)
    have hn : n < b := by
      by_contra! hh
      have hkill : p^n • z = 0 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hh
        rw [ha,pow_add,mul_nsmul,hb,nsmul_zero]
      exact hz hkill
    let a := b-1
    have ha : a+1 = b := by dsimp [a]; omega
    have hnon : p^a • z ≠ 0 := Nat.find_min (hprimary z) (by omega)
    have hp : p • (p^a • z) = 0 := by
      rw [← mul_nsmul,← pow_succ,ha,hb]
    let x : T := ⟨⟨p^a • z,hp⟩,hnon⟩
    refine ⟨x,?_⟩
    exact primeLift_of_le p (show n ≤ a by dsimp [a]; omega) ⟨z,rfl⟩
  obtain ⟨x,hx⟩ := finite_candidate_allPrimeLifts p (fun x : T => x.val.val) h
  exact ⟨x.val.val,x.property,x.val.property,hx⟩

/-- A coherent sequence x₀=0, p x_(a+1)=x_a, with exact orders p^a. -/
structure PrimeTower (G : Type) [AddCommGroup G] (p : ℕ) where
  point : ℕ → G
  zero : point 0 = 0
  down : ∀ a, p • point (a+1) = point a
  first_ne : point 1 ≠ 0

theorem primeTower_exists (p : ℕ) [Finite (killedSubgroup G p)]
    (hprimary : ∀ x : G, ∃ a : ℕ, p^a • x = 0)
    (hunbounded : ∀ a : ℕ, ∃ x : G, p^a • x ≠ 0) :
    Nonempty (PrimeTower G p) := by
  obtain ⟨x,hx,hpx,hdeep⟩ := nonzero_deep_prime_torsion p hprimary hunbounded
  let T := {x : G // hasAllPrimeLifts p x}
  let lift : T → T := fun y => ⟨(hasAllPrimeLifts_lift p y.property).choose,
    (hasAllPrimeLifts_lift p y.property).choose_spec.2⟩
  let F : ℕ → T := Nat.rec ⟨x,hdeep⟩ (fun _ y => lift y)
  let point : ℕ → G := fun a => match a with
    | 0 => 0
    | n+1 => (F n).val
  refine ⟨⟨point,rfl,?_,hx⟩⟩
  intro a
  cases a with
  | zero => exact hpx
  | succ a => exact (hasAllPrimeLifts_lift p (F a).property).choose_spec.1

variable {p : ℕ} (T : PrimeTower G p)

theorem PrimeTower.down_pow (a b : ℕ) : p^b • T.point (a+b) = T.point a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',show a+(b+1)=a+b+1 by omega,mul_nsmul,T.down,ih]

theorem PrimeTower.killed (a : ℕ) : p^a • T.point a = 0 := by
  simpa [T.zero] using T.down_pow 0 a

theorem PrimeTower.exact_order [Fact p.Prime] (a : ℕ) : addOrderOf (T.point a) = p^a := by
  cases a with
  | zero => rw [T.zero,addOrderOf_zero,pow_zero]
  | succ a =>
    apply addOrderOf_eq_prime_pow _ (T.killed _)
    rw [show a+1=1+a by omega,T.down_pow]
    exact T.first_ne

end SelmerRank
