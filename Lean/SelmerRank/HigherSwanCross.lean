import SelmerRank.HigherSwanFlexPoint

/-! An inertia element in residue characteristic two cannot transpose
two of the four three-torsion abscissas while fixing the other two. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open IsLocalRing WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord
variable {A : Type} [CommRing A] [IsDomain A] [ValuationRing A]

theorem swan_cross_ratio (u v : A) (hu : u ≠ 0) (hv : v ≠ 0) (h : u^2-u*v+v^2 = 0) :
    ∃ z : A, u = v*z ∧ z^2-z+1 = 0 := by
  have he (a b : A) (hb : b ≠ 0) (he : a^2-a*b+b^2 = 0) (z : A) (hz : a = b*z) :
      z^2-z+1 = 0 := by
    apply (mul_eq_zero.mp (show b^2*(z^2-z+1) = 0 by rw [hz] at he; linear_combination he)).resolve_left
    exact pow_ne_zero _ hb
  rcases ValuationRing.dvd_total v u with h₁|h₁
  · obtain ⟨z,hz⟩ := h₁
    exact ⟨z,hz,he u v hv h z hz⟩
  obtain ⟨t,ht⟩ := h₁
  have ht' := he v u hu (by linear_combination h) t ht
  have hz : u = v*(1-t) := by rw [ht]; linear_combination u*ht'
  exact ⟨1-t,hz,he u v hv h _ hz⟩

theorem swan_cross_swap (σ : A →+* A) (hσ : ∀ x, σ x - x ∈ maximalIdeal A)
    (h₂ : (2:A) ∈ maximalIdeal A) (u v : A) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u^2-u*v+v^2 = 0) (e : σ u = v) (e' : σ v = u) : False := by
  obtain ⟨z,hz,hr⟩ := swan_cross_ratio u v hu hv h
  have he := congrArg σ hz
  rw [map_mul,e,e',hz,mul_assoc] at he
  have ht : z*σ z = 1 := mul_left_cancel₀ hv (he.symm.trans (mul_one v).symm)
  have hz' : z ≠ 0 := fun h₀ => by rw [h₀,zero_mul] at ht; exact zero_ne_one ht
  have he' : σ z = 1-z := mul_left_cancel₀ hz' (by rw [ht]; linear_combination hr)
  have hx := hσ z
  rw [he',show 1-z-z = 1-2*z by ring] at hx
  exact (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ (by
    simpa using (maximalIdeal A).add_mem hx (Ideal.mul_mem_right z _ h₂)) isUnit_one)


theorem swan_quartic_swap {F : Type} [Field F] (f : A →+* F) (hf : Function.Injective f)
    (W : WeierstrassCurve F) (h₃ : (3:F) ≠ 0) (σ : A →+* A)
    (hσ : ∀ x, σ x - x ∈ maximalIdeal A) (h₂ : (2:A) ∈ maximalIdeal A)
    (x y z t : A) (h₁ : σ x = x) (h₂' : σ y = y) (h₃' : σ z = t) (h₄ : σ t = z)
    (h : Function.Injective ![f x,f y,f z,f t])
    (hr : ∀ i : Fin 4, W.Ψ₃.eval (![f x,f y,f z,f t] i) = 0) : False := by
  have hp := swan_quartic_factor W h₃ _ h hr
  obtain ⟨a,b,c,d⟩ := swan_quartic_vieta W h₃ _ _ _ _ hp
  have he := swan_quartic_cross W _ _ _ _ a b c d
  have hx : x ≠ z := fun e => (show (0:Fin 4) ≠ 2 by decide) (h (congrArg f e))
  have hy : y ≠ t := fun e => (show (1:Fin 4) ≠ 3 by decide) (h (congrArg f e))
  have hx' : x ≠ t := fun e => (show (0:Fin 4) ≠ 3 by decide) (h (congrArg f e))
  have hy' : y ≠ z := fun e => (show (1:Fin 4) ≠ 2 by decide) (h (congrArg f e))
  refine swan_cross_swap σ hσ h₂ ((x-z)*(y-t)) ((x-t)*(y-z))
    (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy))
    (mul_ne_zero (sub_ne_zero.mpr hx') (sub_ne_zero.mpr hy')) ?_ ?_ ?_
  · apply hf
    simp only [map_add,map_sub,map_mul,map_pow,map_zero]
    exact he
  · rw [map_mul,map_sub,map_sub,h₁,h₂',h₃',h₄]
  · rw [map_mul,map_sub,map_sub,h₁,h₂',h₃',h₄]

end SelmerRank.HigherRecord
