import SelmerRank.HigherCubicFrobenius
import Mathlib.Algebra.CubicDiscriminant

/-! A Frobenius permutation of three distinct roots is odd exactly
when there is one fixed root. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord
variable {L : Type} [Field L]

theorem kramer_triple (σ : L →+* L) (x y z : L)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : σ x = x ∨ σ x = y ∨ σ x = z)
    (hy : σ y = x ∨ σ y = y ∨ σ y = z)
    (hz : σ z = x ∨ σ z = y ∨ σ z = z) :
    let d := (x-y)*(x-z)*(y-z)
    let n := ({x,y,z} : Finset L).filter fun a => σ a = a
    (σ d = d ∧ (n.card = 0 ∨ n.card = 3)) ∨ (σ d = -d ∧ n.card = 1) := by
  have h₁ : σ x ≠ σ y := fun h => hxy (σ.injective h)
  have h₂ : σ x ≠ σ z := fun h => hxz (σ.injective h)
  have h₃ : σ y ≠ σ z := fun h => hyz (σ.injective h)
  dsimp
  simp only [map_mul,map_sub,Finset.filter_insert,Finset.filter_singleton]
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> rcases hz with hz|hz|hz <;>
    simp [hx,hy,hz,hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm] at h₁ h₂ h₃ ⊢
  all_goals ring


variable {k : Type} [Field k] [Fintype k]
local notation "M" => AlgebraicClosure k
local notation "φ" => algebraMap k M
local notation "σ" => FiniteField.frobeniusAlgHom k M

theorem kramer_triple_square (a : k) (d : M) (hd : φ a = d^2) :
    IsSquare a ↔ σ d = d := by
  constructor
  · rintro ⟨b,rfl⟩
    have h : (φ b)^2 = d^2 := by rw [pow_two,←map_mul,hd]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
    · rw [←he,(σ).commutes]
    · rw [←neg_eq_iff_eq_neg.mpr he,map_neg,(σ).commutes]
  · intro h
    obtain ⟨b,hb⟩ := cubic_frobenius_fixed d h
    exact ⟨b,(φ).injective (by rw [map_mul,hb,hd,pow_two])⟩

theorem kramer_cubic_partition (h₂ : (2:k) ≠ 0) (a b : k) (hd : -4*a^3-27*b^2 ≠ 0) :
    ∃ x y z : M, (∀ r : M, r^3 + φ a*r + φ b = 0 ↔ r = x ∨ r = y ∨ r = z) ∧
      let S := ({x,y,z} : Finset M).filter fun r => σ r = r
      (IsSquare (-4*a^3-27*b^2) ∧ (S.card = 0 ∨ S.card = 3)) ∨
        (¬ IsSquare (-4*a^3-27*b^2) ∧ S.card = 1) := by
  let P : Cubic k := ⟨1,0,a,b⟩
  have hn : P.a ≠ 0 := one_ne_zero
  have hD : P.discr = -4*a^3-27*b^2 := by simp [P,Cubic.discr]
  obtain ⟨x,y,z,hxyz⟩ := (Cubic.splits_iff_roots_eq_three («φ»:=φ) hn).mp (IsAlgClosed.splits _)
  obtain ⟨hxy,hxz,hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne hn hxyz).mp (hD ▸ hd)
  have h : ∀ r : M, r^3 + φ a*r + φ b = 0 ↔ r = x ∨ r = y ∨ r = z := by
    intro r
    have he := Cubic.mem_roots_iff (P:=Cubic.map φ P)
      (Cubic.ne_zero_of_a_ne_zero ((map_ne_zero φ).mpr hn)) r
    rw [hxyz] at he
    simpa [Cubic.map,P] using he.symm
  have hm (r : M) (hr : r = x ∨ r = y ∨ r = z) : σ r = x ∨ σ r = y ∨ σ r = z := by
    apply (h _).mp
    simpa only [map_add,map_mul,map_pow,(σ).commutes,map_zero] using congrArg σ ((h r).mpr hr)
  refine ⟨x,y,z,h,?_⟩
  have hh := kramer_triple (σ).toRingHom x y z hxy hxz hyz
    (hm _ (Or.inl rfl)) (hm _ (Or.inr (Or.inl rfl))) (hm _ (Or.inr (Or.inr rfl)))
  have he := Cubic.discr_eq_prod_three_roots hn hxyz
  rw [hD,show P.a = 1 from rfl,map_one,one_mul,one_mul] at he
  rw [kramer_triple_square _ _ he]
  rcases hh with hh|hh
  · exact Or.inl hh
  · by_cases ht : σ ((x-y)*(x-z)*(y-z)) = (x-y)*(x-z)*(y-z)
    · exact False.elim ((mul_ne_zero (show (2:M) ≠ 0 by rw [←map_ofNat φ 2]; exact (map_ne_zero φ).mpr h₂)
        (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)))
        (by linear_combination hh.1 - ht))
    · exact Or.inr ⟨ht,hh.2⟩

theorem kramer_cubic_roots (h₂ : (2:k) ≠ 0) (a b : k) (hd : -4*a^3-27*b^2 ≠ 0) :
    let n := Nat.card {r : k // r^3 + a*r + b = 0}
    (IsSquare (-4*a^3-27*b^2) ∧ (n = 0 ∨ n = 3)) ∨
      (¬ IsSquare (-4*a^3-27*b^2) ∧ n = 1) := by
  obtain ⟨x,y,z,h,hh⟩ := kramer_cubic_partition h₂ a b hd
  let S := ({x,y,z} : Finset M).filter fun r => σ r = r
  let f : {r : k // r^3 + a*r + b = 0} → S := fun r =>
    ⟨φ r.val,Finset.mem_filter.mpr ⟨by
      have hr := (h _).mp (by
        rw [←map_pow,←map_mul,←map_add,←map_add,r.property,map_zero] : (φ r.val)^3+φ a*φ r.val+φ b = 0)
      simpa using hr,(σ).commutes _⟩⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext ((φ).injective (congrArg Subtype.val he))
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨hr,hσ⟩ := Finset.mem_filter.mp r.property
    obtain ⟨s,he⟩ := cubic_frobenius_fixed _ hσ
    have hm : s^3+a*s+b = 0 := by
      apply (φ).injective
      rw [map_add,map_add,map_mul,map_pow,map_zero,he,h]
      simpa using hr
    exact ⟨⟨s,hm⟩,Subtype.ext he⟩
  dsimp
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact hh

end SelmerRank.HigherRecord

