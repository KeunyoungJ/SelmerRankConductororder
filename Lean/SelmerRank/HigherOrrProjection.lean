import SelmerRank.HigherOrrPair

/-! The lower group contains the kernel of the dual projection.
Consequently the triangular and compact factors commute with the split
torus on their intersection even after passing to the quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Matrix Set
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
open HigherUnipotent
variable {F : Type} [Field F] {m n k : ℕ} {a b : ℤ}
    (h : (m:ℤ)*k*a+(n:ℤ)*b=0)
local notation "G" => Ker F m n k ⧸ Center F h
local notation "π" => MonoidHom.comp (QuotientGroup.mk' (Center F h)) (dualKer m n k)

theorem dual_projection_surjective : Function.Surjective (π : Ker F m n k →* G) := by
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Center F h) g
  exact ⟨dualKer m n k x,by rw [MonoidHom.comp_apply,dualKer_involutive]⟩

theorem dual_projection_kernel (x : Ker F m n k) (hx : π x = 1) :
    x ∈ lowerPair m n k F := by
  obtain ⟨t,ht⟩ := (QuotientGroup.eq_one_iff (dualKer m n k x)).mp hx
  rw [←dualKer_involutive x,←ht,dual_center]
  exact pair_lower_center h _

theorem dual_projection_lower (x : Ker F m n k) (hx : π x ∈ (lowerPair m n k F).map π) :
    x ∈ lowerPair m n k F := by
  obtain ⟨y,hy,e⟩ := hx
  have h₀ := dual_projection_kernel h (x*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  have h₁ := (lowerPair m n k F).mul_mem h₀ hy
  rwa [inv_mul_cancel_right] at h₁

theorem dual_projection_commutes (C : Subgroup (GL (Fin m) F)) (D : Subgroup (GL (Fin n) F))
    (hC : ∀ g ∈ C, ∀ i j, (g⁻¹).val i j = 0 ↔ g.val j i = 0)
    (hD : ∀ g ∈ D, ∀ i j, (g⁻¹).val i j = 0 ↔ g.val j i = 0)
    (s : Fin m → F) (t : Fin n → F) (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (d₁ : GeneralLinearGroup.det (diagonalGL s hs) = 1)
    (d₂ : GeneralLinearGroup.det (diagonalGL t ht) = 1)
    (g : G) (hg : g ∈ (lowerPair m n k F).map π) (hc : g ∈ (blockGroup C D).map π) :
    Commute (π (make (diagonalGL s hs) (diagonalGL t ht) d₁ d₂)) g := by
  obtain ⟨x,hx,rfl⟩ := hc
  exact (lower_pair_commutes x (dual_projection_lower h x hg)
    (hC _ hx.1) (hD _ hx.2) s t hs ht d₁ d₂).map π

end SelmerRank.HigherSiegel
