import SelmerRank.LocalProjectiveMatrixCoset

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable {m n k : ℕ}

theorem localGL_smul_unit {g : Matrix (Fin m) (Fin m) (LocalField v)}
    (hg : localGL v g) (s : LocalField v) (hs : localValuation v s=1) :
    localGL v (s • g) := by
  refine ⟨?_,?_⟩
  · intro i j
    simpa only [Matrix.smul_apply,smul_eq_mul,map_mul,hs,one_mul] using hg.1 i j
  · rw [Matrix.det_smul,Fintype.card_fin,map_mul,map_pow,hs,one_pow,one_mul,hg.2]

/-- For the determinant-character-one pairs with central torus
(t⁻² I_m,t I_n), independent projective matrix coset equality
implies equality up to this single central torus and a character-one
integral pair. This uses the actual determinant equation. -/
theorem constrainedPairCoset_of_projective (hm : 0<m) (hkn : n*k=2*m)
    (g g' : Matrix (Fin m) (Fin m) (LocalField v))
    (h h' : Matrix (Fin n) (Fin n) (LocalField v))
    (hg : g.det*h.det^k=1) (hg' : g'.det*h'.det^k=1)
    (he : localProjectiveMatrixRel v g g') (he' : localProjectiveMatrixRel v h h') :
    ∃ t : LocalField v,t≠0 ∧ ∃ (u : Matrix (Fin m) (Fin m) (LocalField v))
      (w : Matrix (Fin n) (Fin n) (LocalField v)),
      localGL v u ∧ localGL v w ∧ u.det*w.det^k=1 ∧
      g'=t⁻¹^2 • (g*u) ∧ h'=t • (h*w) := by
  obtain ⟨z,hz,u,hu,rfl⟩ := he
  obtain ⟨t,ht,w,hw,rfl⟩ := he'
  let s := z*t^2
  have hscalar : s^m*(u.det*w.det^k)=1 := by
    simp only [Matrix.det_smul,Fintype.card_fin,Matrix.det_mul,mul_pow,← pow_mul,hkn] at hg'
    have he : (z*t^2)^m*(u.det*w.det^k)*(g.det*h.det^k)=1 := by
      rw [← hg']
      rw [mul_pow,pow_mul]
      ring
    simpa only [hg,mul_one,s] using he
  have hs : localValuation v s=1 := by
    have h := congrArg (localValuation v) hscalar
    simp only [map_mul,map_pow,hu.2,hw.2,one_pow,mul_one,map_one] at h
    exact (pow_eq_one_iff_of_nonneg zero_le (Nat.ne_of_gt hm)).mp h
  refine ⟨t,ht,s • u,w,localGL_smul_unit v hu s hs,hw,?_,?_,rfl⟩
  · rw [Matrix.det_smul,Fintype.card_fin, mul_assoc]
    exact hscalar
  · rw [Matrix.mul_smul,smul_smul]
    congr 1
    dsimp [s]
    field_simp

end SelmerRank
