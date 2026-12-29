import SelmerRank.CubicUnitRatio

/-! Comparison of the two cyclic cohomology indices of a torsion-free
subgroup under an involution. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Subgroup SelmerRank.CubicNormIndex
open scoped Classical
namespace SelmerRank.HigherRecord
variable {A : Type} [CommGroup A]

theorem square_index_finite (H J : Subgroup A) (h : H ≤ J) (hj : H.relIndex J ≠ 0)
    (hk : (powMonoidHom 2 : A →* A).ker ⊓ J = ⊥) :
    (H.map (powMonoidHom 2)).relIndex H = (J.map (powMonoidHom 2)).relIndex J := by
  have he := index_factor (powMonoidHom 2) H J h
  rw [hk, relIndex_bot_right, one_mul] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj)
  have hp (G : Subgroup A) : G.map (powMonoidHom 2) ≤ G :=
    map_le_iff_le_comap.mpr (fun _ hx => G.pow_mem hx _)
  rw [relIndex_mul_relIndex _ _ _ (hp H) h, ← he, mul_comm ((J.map (powMonoidHom 2)).relIndex J),
    relIndex_mul_relIndex _ _ _ (map_mono h) (hp J)]

theorem square_index_kernel (P : Subgroup A) (N : A →* A)
    (hN : P.map N ≤ P) (hk : (powMonoidHom 2 : A →* A).ker ⊓ P = ⊥) :
    (P.map (powMonoidHom 2)).relIndex P =
      ((P ⊓ N.ker).map (powMonoidHom 2)).relIndex (P ⊓ N.ker) *
      ((P.map N).map (powMonoidHom 2)).relIndex (P.map N) := by
  have h := index_factor N (P.map (powMonoidHom 2)) P
    (map_le_iff_le_comap.mpr (fun _ hx => P.pow_mem hx _))
  have e : (powMonoidHom 2).comp N = N.comp (powMonoidHom 2) := by
    ext x
    exact (map_pow N x 2).symm
  have h' : P.map (powMonoidHom 2) ⊓ (P ⊓ N.ker) = (P ⊓ N.ker).map (powMonoidHom 2) := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,_,hn⟩
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      apply (eq_bot_iff.mp hk : _ ≤ ⊥)
      refine ⟨?_,hN ⟨y,hy,rfl⟩⟩
      change N y ^ 2 = 1
      rw [← map_pow]
      exact hn
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,P.pow_mem hy _,N.ker.pow_mem hn _⟩
  rw [inf_comm N.ker, ← inf_relIndex_right _ (P ⊓ N.ker), h', map_map, ← e, ← map_map] at h
  exact h.symm

theorem quadratic_unit_index (P : Subgroup A) (N D : A →* A)
    (hN : P.map N ≤ P ⊓ D.ker) (hD : P.map D ≤ P ⊓ N.ker)
    (hA : ∀ x ∈ D.ker, N x = x^2) (hB : ∀ x ∈ N.ker, D x = (x^2)⁻¹)
    (hk : (powMonoidHom 2 : A →* A).ker ⊓ P = ⊥)
    (p r : ℕ) (hP : (P.map (powMonoidHom 2)).relIndex P = 2^p)
    (hX : ((P ⊓ D.ker).map (powMonoidHom 2)).relIndex (P ⊓ D.ker) = 2^r) :
    unitIndex P N D ≠ 0 ∧
      2^p * unitIndex P N D = (2^r)^2 * unitIndex P D N := by
  let X := P ⊓ D.ker
  let Y := P ⊓ N.ker
  have hx : X.map N = X.map (powMonoidHom 2) := by
    ext z
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,(hA x hx.2).symm.trans he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,hx,(hA x hx.2).trans he⟩⟩
  have hy : Y.map D = Y.map (powMonoidHom 2) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y⁻¹,Y.inv_mem hy,by change (y⁻¹)^2 = D y; rw [inv_pow,hB y hy.2]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y⁻¹,Y.inv_mem hy,by rw [hB _ (N.ker.inv_mem hy.2),inv_pow,inv_inv]; rfl⟩
  have a := unit_index_factor P N D hN
  rw [show P ⊓ D.ker = X from rfl,hx,hX] at a
  have b := unit_index_factor P D N hD
  rw [show P ⊓ N.ker = Y from rfl,hy,sup_comm] at b
  have hi : (P.map N).relIndex X ≠ 0 := left_ne_zero_of_mul (a.symm.trans_ne (pow_ne_zero _ (by decide)))
  have hj : (powMonoidHom 2 : A →* A).ker ⊓ X = ⊥ :=
    eq_bot_iff.mpr (inf_le_inf_left _ (show X ≤ P from inf_le_left) |>.trans (le_of_eq hk))
  have c := square_index_kernel P N (hN.trans inf_le_left) hk
  rw [square_index_finite _ _ hN hi hj,hX,hP,b] at c
  refine ⟨hi,?_⟩
  rw [c,sq,show (P ⊓ D.ker ⊔ Y) = (X ⊔ P ⊓ N.ker) from rfl]
  calc
    _ = (unitIndex P N D * (X ⊔ P ⊓ N.ker).relIndex P) * 2^r * unitIndex P D N := by ac_rfl
    _ = _ := by rw [←a]

end SelmerRank.HigherRecord

