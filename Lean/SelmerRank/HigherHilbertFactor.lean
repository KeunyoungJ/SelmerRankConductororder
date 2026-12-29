import SelmerRank.HigherHilbertTraceDiff

/-! A local quotient by the trace-compatible lattice preserves
the fixed and norm-one computations. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

section Factor
variable {A : Type} [CommGroup A] (U : Subgroup A) (N D : A →* A)

theorem hilbert_factor_exact (hND : ∀ x, D (N x) = 1) (hN : N.ker = D.range) (hU : U.map N = U ⊓ D.ker)
    (x : A) (hx : N x ∈ U) :
    ∃ y : A, D y / x ∈ U := by
  have h₁ : N x ∈ (U).map N := by
    rw [hU]
    refine ⟨hx,?_⟩
    exact hND x
  obtain ⟨u,hu,he⟩ := h₁
  have h₂ : x/u ∈ N.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_div,he,div_self']
  rw [hN] at h₂
  obtain ⟨y,hy⟩ := h₂
  refine ⟨y,?_⟩
  rw [hy,div_div_cancel_left]
  exact U.inv_mem hu

theorem hilbert_factor_fixed (hD : U.map D = U ⊓ N.ker)
    (hND : ∀ x, N (D x) = 1)
    (x : A) (hx : D x ∈ U) :
    ∃ y : A, D y = 1 ∧ x/y ∈ U := by
  have h₁ : D x ∈ U.map D := by rw [hD]; exact ⟨hx,hND x⟩
  obtain ⟨u,hu,he⟩ := h₁
  exact ⟨x/u,by rw [map_div,he,div_self'],by rw [div_div_eq_mul_div,mul_div_cancel_left]; exact hu⟩

end Factor

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)

include hσ in
theorem hilbert_trace_exact (x : (QuadraticField d h)ˣ)
    (hx : hilbertNorm d h σ x ∈ hilbertTrace v d h hd n hn) :
    ∃ y, hilbertDiff d h σ y / x ∈ hilbertTrace v d h hd n hn :=
  hilbert_factor_exact _ _ _ (fun z => hilbert_norm_fixed d h σ hσ ⟨z,rfl⟩)
    (hilbert_norm_kernel d h σ hσ).symm (hilbert_trace_norm v d h σ hσ hd n hn) x hx

include hσ in
theorem hilbert_trace_base (hm : 2*localNatOrder v (2:LocalIntegers v) ≤ n)
    (x : (QuadraticField d h)ˣ)
    (hx : hilbertDiff d h σ x ∈ hilbertTrace v d h hd n hn) :
    ∃ a : (LocalField v)ˣ, x / Units.map (algebraMap (LocalField v) (QuadraticField d h)).toMonoidHom a
      ∈ hilbertTrace v d h hd n hn := by
  obtain ⟨y,hy,hy'⟩ := hilbert_factor_fixed _ _ _
    (hilbert_trace_difference v d h σ hσ hd n hn hm)
    (fun z => (hilbert_norm_kernel d h σ hσ).le ⟨z,rfl⟩) x hx
  have h₁ : σ y.val / y.val = 1 := (hilbert_diff_value _ _ _ _).symm.trans (congrArg Units.val hy)
  obtain ⟨a,ha⟩ := hilbert_fixed_field d h σ hσ y.val ((div_eq_one_iff_eq y.ne_zero).mp h₁)
  have ha₀ : a ≠ 0 := fun he => y.ne_zero (ha.symm.trans (by rw [he,map_zero]))
  refine ⟨Units.mk0 _ ha₀,?_⟩
  rw [show Units.map _ (Units.mk0 a ha₀) = y from Units.ext ha]
  exact hy'
end SelmerRank.HigherRecord

