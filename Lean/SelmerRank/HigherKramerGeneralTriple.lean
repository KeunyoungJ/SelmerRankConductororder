import SelmerRank.HigherKramerTriple

/-! The discriminant square class detects the number of rational roots of a general monic cubic. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "M" => AlgebraicClosure k
local notation "φ" => algebraMap k M
local notation "σ" => FiniteField.frobeniusAlgHom k M

theorem kramer_general_cubic_partition (h₂ : (2:k) ≠ 0) (j a b : k) (hd : (Cubic.mk 1 j a b).discr ≠ 0) :
    ∃ x y z : M, (∀ r : M, r^3 + φ j*r^2 + φ a*r + φ b = 0 ↔ r = x ∨ r = y ∨ r = z) ∧
      let S := ({x,y,z} : Finset M).filter fun r => σ r = r
      (IsSquare ((Cubic.mk 1 j a b).discr) ∧ (S.card = 0 ∨ S.card = 3)) ∨
        (¬ IsSquare ((Cubic.mk 1 j a b).discr) ∧ S.card = 1) := by
  let P : Cubic k := ⟨1,j,a,b⟩
  have hn : P.a ≠ 0 := one_ne_zero
  have hD : P.discr = (Cubic.mk 1 j a b).discr := rfl
  obtain ⟨x,y,z,hxyz⟩ := (Cubic.splits_iff_roots_eq_three («φ»:=φ) hn).mp (IsAlgClosed.splits _)
  obtain ⟨hxy,hxz,hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne hn hxyz).mp (hD ▸ hd)
  have h : ∀ r : M, r^3 + φ j*r^2 + φ a*r + φ b = 0 ↔ r = x ∨ r = y ∨ r = z := by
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

theorem kramer_general_cubic_roots (h₂ : (2:k) ≠ 0) (j a b : k) (hd : (Cubic.mk 1 j a b).discr ≠ 0) :
    let n := Nat.card {r : k // r^3 + j*r^2 + a*r + b = 0}
    (IsSquare ((Cubic.mk 1 j a b).discr) ∧ (n = 0 ∨ n = 3)) ∨
      (¬ IsSquare ((Cubic.mk 1 j a b).discr) ∧ n = 1) := by
  obtain ⟨x,y,z,h,hh⟩ := kramer_general_cubic_partition h₂ j a b hd
  let S := ({x,y,z} : Finset M).filter fun r => σ r = r
  let f : {r : k // r^3 + j*r^2 + a*r + b = 0} → S := fun r =>
    ⟨φ r.val,Finset.mem_filter.mpr ⟨by
      have hr := (h _).mp (by
        rw [←map_pow,←map_pow,←map_mul,←map_mul,←map_add,←map_add,←map_add,r.property,map_zero] : (φ r.val)^3+φ j*(φ r.val)^2+φ a*φ r.val+φ b = 0)
      simpa using hr,(σ).commutes _⟩⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext ((φ).injective (congrArg Subtype.val he))
  have hs : Function.Surjective f := by
    intro r
    obtain ⟨hr,hσ⟩ := Finset.mem_filter.mp r.property
    obtain ⟨s,he⟩ := cubic_frobenius_fixed _ hσ
    have hm : s^3+j*s^2+a*s+b = 0 := by
      apply (φ).injective
      rw [map_add,map_add,map_add,map_mul,map_mul,map_pow,map_pow,map_zero,he,h]
      simpa using hr
    exact ⟨⟨s,hm⟩,Subtype.ext he⟩
  dsimp
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact hh

end SelmerRank.HigherRecord
