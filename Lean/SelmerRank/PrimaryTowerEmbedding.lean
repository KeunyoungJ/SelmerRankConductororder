import SelmerRank.PadicGenerators

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace SelmerRank
variable {G : Type} [AddCommGroup G] {H : Type} [AddCommGroup H]
variable {p : ℕ} [Fact p.Prime]

def padicPrimeTower (p : ℕ) [Fact p.Prime] : PrimeTower (PadicDivisible p) p where
  point := padicGenerator p
  zero := by
    have h := padicGenerator_down p 0 0
    have h' := padicDivision_killed p 0 1
    simpa [padicGenerator] using h'
  down a := by simpa using padicGenerator_down p a 1
  first_ne := by
    intro h
    have h' := padicGenerator_order p 1
    rw [h,addOrderOf_zero,pow_one] at h'
    exact (Fact.out : p.Prime).ne_one h'.symm

theorem PrimeTower.same_level_iff (T : PrimeTower G p) (U : PrimeTower H p) (a n m : ℕ) :
    n • T.point a = m • T.point a ↔ n • U.point a = m • U.point a := by
  have hT : n • T.point a = m • T.point a ↔ (p^a:ℤ) ∣ (n:ℤ)-(m:ℤ) := by
    have h := addOrderOf_dvd_sub_iff_zsmul_eq_zsmul (x:=T.point a) (a:=(n:ℤ)) (b:=(m:ℤ))
    rw [T.exact_order] at h
    exact_mod_cast h.symm
  have hU : n • U.point a = m • U.point a ↔ (p^a:ℤ) ∣ (n:ℤ)-(m:ℤ) := by
    have h := addOrderOf_dvd_sub_iff_zsmul_eq_zsmul (x:=U.point a) (a:=(n:ℤ)) (b:=(m:ℤ))
    rw [U.exact_order] at h
    exact_mod_cast h.symm
  exact hT.trans hU.symm

theorem PrimeTower.compare (T : PrimeTower G p) (U : PrimeTower H p) (a b n m : ℕ) :
    n • T.point a = m • T.point b ↔ n • U.point a = m • U.point b := by
  have hT : n • T.point a = m • T.point b ↔
      (p^b*n) • T.point (a+b) = (p^a*m) • T.point (a+b) := by
    rw [mul_nsmul,mul_nsmul,T.down_pow,show a+b=b+a by omega,T.down_pow]
  have hU : n • U.point a = m • U.point b ↔
      (p^b*n) • U.point (a+b) = (p^a*m) • U.point (a+b) := by
    rw [mul_nsmul,mul_nsmul,U.down_pow,show a+b=b+a by omega,U.down_pow]
  exact hT.trans ((T.same_level_iff U (a+b) _ _).trans hU.symm)

def primeTowerPadicMap (T : PrimeTower G p) (x : PadicDivisible p) : G :=
  (padicDivisible_repr p x).choose_spec.choose • T.point (padicDivisible_repr p x).choose

theorem primeTowerPadicMap_nsmul (T : PrimeTower G p) (a n : ℕ) :
    primeTowerPadicMap T (n • padicGenerator p a) = n • T.point a := by
  unfold primeTowerPadicMap
  apply ((padicPrimeTower p).compare T _ _ _ _).mp
  exact (padicDivisible_repr p (n • padicGenerator p a)).choose_spec.choose_spec

def primeTowerPadicHom (T : PrimeTower G p) : PadicDivisible p →+ G where
  toFun := primeTowerPadicMap T
  map_zero' := by
    have h := primeTowerPadicMap_nsmul T 0 0
    simpa using h
  map_add' x y := by
    obtain ⟨a,n,ha⟩ := padicDivisible_repr p x
    obtain ⟨b,m,hb⟩ := padicDivisible_repr p y
    rw [← ha,← hb]
    have he₁ : n • padicGenerator p a = (p^b*n) • padicGenerator p (a+b) := by
      rw [mul_nsmul,padicGenerator_down]
    have he₂ : m • padicGenerator p b = (p^a*m) • padicGenerator p (a+b) := by
      rw [mul_nsmul,show a+b=b+a by omega,padicGenerator_down]
    rw [he₁,he₂,← add_nsmul,primeTowerPadicMap_nsmul,primeTowerPadicMap_nsmul,primeTowerPadicMap_nsmul,add_nsmul]

theorem primeTowerPadicHom_injective (T : PrimeTower G p) :
    Function.Injective (primeTowerPadicHom T) := by
  intro x y h
  obtain ⟨a,n,ha⟩ := padicDivisible_repr p x
  obtain ⟨b,m,hb⟩ := padicDivisible_repr p y
  rw [← ha,← hb]
  rw [← ha,← hb] at h
  change primeTowerPadicMap T (n • padicGenerator p a) = primeTowerPadicMap T (m • padicGenerator p b) at h
  rw [primeTowerPadicMap_nsmul,primeTowerPadicMap_nsmul] at h
  exact (T.compare (padicPrimeTower p) a b n m).mp h

end SelmerRank
