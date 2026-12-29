import SelmerRank.HigherPfaffianFactor
import SelmerRank.HomogeneousLineWitness
import SelmerRank.PfaffianSectionDiscriminant

/-! Evaluate a discriminant factor along the universal scalar ray.
This gives a single exponent, independent of the vector in the
section and of the specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Polynomial
open scoped Classical
namespace SelmerRank.HigherSiegel

theorem factor_nonzero :
    MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial ≠ 0 := by
  intro hz
  have he := pfaffianDiscriminantPolynomial_eval (SectionKernel.pfaffianSection (1:ℚ) 0)
  rw [hz,map_zero,pfaffianSection_discriminant] at he
  norm_num at he

theorem factor_scale {R : Type} [CommRing R] (s : R) (y : Fin 50 → R) :
    pfaffianDiscriminant (fun i => s*y i) = s^60 * pfaffianDiscriminant y := by
  rw [←pfaffianDiscriminantPolynomial_eval,←pfaffianDiscriminantPolynomial_eval]
  exact homogeneous_evaluation_scale (pfaffianDiscriminantPolynomial_homogeneous.map
    (Int.castRingHom R)) s y

theorem factor_scaled_path {T : Type} [CommRing T] {R : Type} [CommRing R]
    (φ : R →+* T) (t : T) (u : Fin 50 → R) :
    pfaffianDiscriminant (fun i => t * φ (u i)) = φ (pfaffianDiscriminant u) * t^60 := by
  rw [pfaffianDiscriminant_map u φ,mul_comm]
  exact factor_scale t (fun i => φ (u i))

theorem factor_ray_generic {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {p q : FactorPoly}
    (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial)
    (u : Fin 50 → R) (hd : pfaffianDiscriminant u ≠ 0) :
    ∃ k l : ℕ, k+l=60 ∧ ∀ (φ : R →+* ℚ) (t : ℚ),
      pathEval p (fun i => t * φ (u i)) = pathEval p (fun i => φ (u i)) * t^k ∧
      pathEval q (fun i => t * φ (u i)) = pathEval q (fun i => φ (u i)) * t^l := by
  let x : Fin 50 → R[X] := fun i => X * C (u i)
  have he : pfaffianDiscriminant x = C (pfaffianDiscriminant u) * X^60 := by
    exact factor_scaled_path C X u
  obtain ⟨hkl,hp⟩ := path_factor h x hd he
  obtain ⟨_,hq⟩ := path_factor (by rw [mul_comm]; exact h : q*p = _) x hd he
  have hs (p : FactorPoly) (d : ℕ) (h' : ∀ t : R,
      pathEval p (fun i => (x i).eval t) = pathEval p (fun i => (x i).eval 1) * t^d)
      (φ : R →+* ℚ) (t : ℚ) :
      pathEval p (fun i => t*φ (u i)) = pathEval p (fun i => φ (u i)) * t^d := by
    have hv := congrArg φ (h' (algebraMap ℚ R t))
    rw [path_eval_map,map_mul,map_pow,path_eval_map,
      show φ (algebraMap ℚ R t) = t from congrArg (fun f : ℚ →+* ℚ => f t)
        (Subsingleton.elim (φ.comp (algebraMap ℚ R)) (RingHom.id ℚ))] at hv
    have ht : φ ∘ (fun i => (x i).eval (algebraMap ℚ R t)) = fun i => t*φ (u i) := by
      funext i
      change φ (eval _ (X * C (u i))) = _
      rw [eval_mul,eval_C,eval_X,map_mul]
      exact congrArg (· * φ (u i)) (congrArg (fun f : ℚ →+* ℚ => f t)
        (Subsingleton.elim (φ.comp (algebraMap ℚ R)) (RingHom.id ℚ)))
    have ho : φ ∘ (fun i => (x i).eval 1) = fun i => φ (u i) := by
      funext i
      change φ (eval 1 (X * C (u i))) = _
      rw [eval_mul,eval_C,eval_X,one_mul]
    rw [ht,ho] at hv
    exact hv
  exact ⟨_,_,hkl,fun y t => ⟨hs p _ hp y t,hs q _ hq y t⟩⟩

theorem factor_ray {p q : FactorPoly}
    (h : p*q = MvPolynomial.map (Int.castRingHom ℚ) pfaffianDiscriminantPolynomial) :
    ∃ k l : ℕ, k+l=60 ∧ ∀ (x : Fin 50 → ℚ) (t : ℚ),
      pathEval p (fun i => t * x i) = pathEval p x * t^k ∧
      pathEval q (fun i => t * x i) = pathEval q x * t^l := by
  let U := FactorPoly
  let u : Fin 50 → U := MvPolynomial.X
  have hd : pfaffianDiscriminant u ≠ 0 := by
    rw [←path_eval_disc]
    change MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X _ ≠ 0
    rw [MvPolynomial.eval₂_eta]
    exact factor_nonzero
  obtain ⟨k,l,he,hf⟩ := factor_ray_generic h u hd
  refine ⟨k,l,he,fun y t => ?_⟩
  let w := fun i => MvPolynomial.eval y (u i)
  have h₁ : w = y := funext fun i => MvPolynomial.eval_X i
  rw [←h₁]
  exact hf (MvPolynomial.eval y) t

end SelmerRank.HigherSiegel
