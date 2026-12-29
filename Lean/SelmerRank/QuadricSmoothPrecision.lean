import SelmerRank.QuadricSmoothCosets
import SelmerRank.MatrixSpanResiduePrecision

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Actual level-four smooth admissible cosets are stable at a fixed
linear precision in the discriminant order. The extra output residue
digit preserves the full smoothness test. -/
theorem smoothAdmissibleQuadricCosets_eq_of_congruent (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a b : Fin 20→LocalIntegers v),
      integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0→
      ∀ j : ℕ,C*(quadricDiscriminantOrder v a+1)≤j→localVectorCongruent v a b j→
      smoothAdmissibleQuadricCosets v a=smoothAdmissibleQuadricCosets v b := by
  obtain ⟨N,hN,hCartan⟩ := admissibleQuadricCartan (K:=K) hs
  refine ⟨3*N+1,by positivity,?_⟩
  have hf (v : FinitePrime K) (a b : Fin 20→LocalIntegers v)
      (ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0)
      (j : ℕ) (hj : 3*(N*quadricDiscriminantOrder v a)+1≤j)
      (he : localVectorCongruent v a b j) :
      smoothAdmissibleQuadricCosets v a⊆smoothAdmissibleQuadricCosets v b := by
    rintro s ⟨g,h,c,hdet,hc,hzero,hsmooth,rfl⟩
    let a₀ := fun i=>(a i:LocalField v)
    let b₀ := fun i=>(b i:LocalField v)
    have hci (i : Fin 20) : quadricVectorTransform a₀ g h i=(c i:LocalField v) := congrFun hc i
    have hg : localVectorIntegral v (quadricVectorTransform a₀ g h) := by
      intro i
      rw [hci i]
      exact (c i).property
    obtain ⟨p,q,hp,hq,hd,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩ :=
      hCartan v a ha g h hdet hg
    have hp'' (i : Fin 2) : p 0≤p i ∧ p i≤p 0+(N*quadricDiscriminantOrder v a:ℕ) :=
      ⟨hp (Fin.zero_le i),by have hh := hp' i; omega⟩
    have hq'' (i : Fin 4) : q 0≤q i ∧ q i≤q 0+(N*quadricDiscriminantOrder v a:ℕ) :=
      ⟨hq (Fin.zero_le i),by have hh := hq' i; omega⟩
    have hw (i : Fin 2) (r s : Fin 4) : (1:ℤ)-(j:ℤ)≤p i+q r+q s := by
      have h := matrixSpanCartan_weight_lower (k:=1) (by decide) (by decide) p q (p 0) (q 0)
        hp'' hq'' (by simpa using hd) i r s
      omega
    have hD := matrixSpanTransform_residue_bound v (quadricTensor a₀) (quadricTensor b₀)
      p q U V W X hU hV hW hX j 1 (quadricTensor_congruent v a b j he) hw
    rw [←hgE,←hhE,←quadricVectorTransform_tensor,←quadricVectorTransform_tensor] at hD
    have hdiff (i : Fin 20) : localValuation v
        (quadricVectorTransform a₀ g h i-quadricVectorTransform b₀ g h i)≤residueThreshold 1 := by
      have H := hD (quadricTorusIndex i).1 (quadricTorusIndex i).2.1 (quadricTorusIndex i).2.2
      change localValuation v (quadricTensorCoefficients (quadricTensor (quadricVectorTransform a₀ g h)) i-
        quadricTensorCoefficients (quadricTensor (quadricVectorTransform b₀ g h)) i)≤_ at H
      rwa [quadricTensorCoefficients_tensor,quadricTensorCoefficients_tensor] at H
    have hb : localVectorIntegral v (quadricVectorTransform b₀ g h) := by
      intro i
      have hv := (localValuation v).map_sub
        (quadricVectorTransform a₀ g h i)
        (quadricVectorTransform a₀ g h i-quadricVectorTransform b₀ g h i)
      rw [sub_sub_cancel] at hv
      exact hv.trans (max_le (hg i) ((hdiff i).trans (by simp [residueThreshold])))
    let d : Fin 20→LocalIntegers v := fun i=>⟨quadricVectorTransform b₀ g h i,hb i⟩
    have hr : IsLocalRing.residue (LocalIntegers v) ∘ c=
        IsLocalRing.residue (LocalIntegers v) ∘ d := by
      funext i
      change IsLocalRing.residue (LocalIntegers v) (c i)=IsLocalRing.residue (LocalIntegers v) (d i)
      rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,←localResidueIdeal_one]
      change localValuation v ((c i:LocalField v)-(d i:LocalField v))≤residueThreshold 1
      rw [←hci i]
      exact hdiff i
    refine ⟨g,h,d,hdet,rfl,?_ ,?_ ,rfl⟩
    · rw [←hr]; exact hzero
    · rw [←hr]; exact hsmooth
  intro v a b ha j hj he
  have hprec : quadricDiscriminantOrder v a<j := by nlinarith
  have hcon := integralPolynomialValue_congruent v (quadricDiscriminantPolynomial ℤ) a b j he
  obtain ⟨hb,hν⟩ := localNatOrder_eq_of_congruent v ha j hprec hcon
  have hj' : 3*(N*quadricDiscriminantOrder v a)+1≤j := by nlinarith
  refine Set.Subset.antisymm (hf v a b ha j hj' he) ?_
  apply hf v b a hb j ?_ (localVectorCongruent_symm v he)
  change quadricDiscriminantOrder v b=quadricDiscriminantOrder v a at hν
  rw [hν]
  exact hj'

end SelmerRank
