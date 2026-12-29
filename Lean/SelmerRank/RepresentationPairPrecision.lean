import SelmerRank.RepresentationSpanCongruence
import SelmerRank.QuadricLocalCartan
import SelmerRank.PfaffianLocalCartan

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Uniform residue precision for the complete actual level-four
admissible coset set. -/
theorem admissibleQuadricCosets_eq_of_congruent (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a b : Fin 20→LocalIntegers v),
      integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0→
      ∀ j : ℕ,C*(quadricDiscriminantOrder v a+1)≤j→localVectorCongruent v a b j→
        admissibleQuadricCosets v a=admissibleQuadricCosets v b := by
  obtain ⟨N,hN,hCartan⟩ := admissibleQuadricCartan (K:=K) hs
  refine ⟨3*N+1,by positivity,?_⟩
  have hforward (v : FinitePrime K) (a b : Fin 20→LocalIntegers v)
      (ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0)
      (j : ℕ) (hj : 3*(N*quadricDiscriminantOrder v a)≤j)
      (he : localVectorCongruent v a b j) :
      admissibleQuadricCosets v a⊆admissibleQuadricCosets v b := by
    intro s hs
    obtain ⟨g,h,hdet,haInt,rfl⟩ := hs
    obtain ⟨p,q,hp,hq,hd,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩ := hCartan v a ha g h hdet haInt
    have hp'' (i : Fin 2) : p 0≤p i ∧ p i≤p 0+(N*quadricDiscriminantOrder v a:ℕ) :=
      ⟨hp (Fin.zero_le i),by have hh := hp' i; omega⟩
    have hq'' (i : Fin 4) : q 0≤q i ∧ q i≤q 0+(N*quadricDiscriminantOrder v a:ℕ) :=
      ⟨hq (Fin.zero_le i),by have hh := hq' i; omega⟩
    have hw (i : Fin 2) (r s : Fin 4) : -(j:ℤ)≤p i+q r+q s := by
      have h := matrixSpanCartan_weight_lower (k:=1) (by decide) (by decide) p q (p 0) (q 0) hp'' hq'' (by simpa using hd) i r s
      omega
    have haI := (quadricVectorTransform_integral_iff_span v _ g h).mp haInt
    rw [hgE,hhE] at haI
    have hI := matrixSpanTransform_integral_of_congruent v
      (quadricTensor (fun i=>(a i:LocalField v)))
      (quadricTensor (fun i=>(b i:LocalField v)))
      p q U V W X hU hV hW hX j (quadricTensor_congruent v a b j he) hw haI
    rw [← hgE,← hhE] at hI
    exact ⟨g,h,hdet,(quadricVectorTransform_integral_iff_span v _ g h).mpr hI,rfl⟩
  intro v a b ha j hj he
  have hprec : quadricDiscriminantOrder v a<j := by nlinarith
  have hcon := integralPolynomialValue_congruent v (quadricDiscriminantPolynomial ℤ) a b j he
  obtain ⟨hb,hν⟩ := localNatOrder_eq_of_congruent v ha j hprec hcon
  have hJ : 3*(N*quadricDiscriminantOrder v a)≤j := by nlinarith
  refine Set.Subset.antisymm (hforward v a b ha j hJ he) ?_
  apply hforward v b a hb j ?_ (localVectorCongruent_symm v he)
  change quadricDiscriminantOrder v b=quadricDiscriminantOrder v a at hν
  rw [hν]
  exact hJ

/-- Uniform residue precision for the complete actual level-five
admissible coset set. -/
theorem admissiblePfaffianCosets_eq_of_congruent (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianRelativeInvariantInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a b : Fin 50→LocalIntegers v),
      integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0→
      ∀ j : ℕ,C*(pfaffianDiscriminantOrder v a+1)≤j→localVectorCongruent v a b j→
        admissiblePfaffianCosets v a=admissiblePfaffianCosets v b := by
  obtain ⟨N,hN,hCartan⟩ := admissiblePfaffianCartan (K:=K) hs hInv
  refine ⟨3*N+1,by positivity,?_⟩
  have hforward (v : FinitePrime K) (a b : Fin 50→LocalIntegers v)
      (ha : integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0)
      (j : ℕ) (hj : 3*(N*pfaffianDiscriminantOrder v a)≤j)
      (he : localVectorCongruent v a b j) :
      admissiblePfaffianCosets v a⊆admissiblePfaffianCosets v b := by
    intro s hs
    obtain ⟨g,h,hdet,haInt,rfl⟩ := hs
    obtain ⟨p,q,hp,hq,hd,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩ := hCartan v a ha g h hdet haInt
    have hp'' (i : Fin 5) : p 0≤p i ∧ p i≤p 0+(N*pfaffianDiscriminantOrder v a:ℕ) :=
      ⟨hp (Fin.zero_le i),by have hh := hp' i; omega⟩
    have hq'' (i : Fin 5) : q 0≤q i ∧ q i≤q 0+(N*pfaffianDiscriminantOrder v a:ℕ) :=
      ⟨hq (Fin.zero_le i),by have hh := hq' i; omega⟩
    have hw (i : Fin 5) (r s : Fin 5) : -(j:ℤ)≤p i+q r+q s := by
      have h := matrixSpanCartan_weight_lower (k:=2) (by decide) (by decide) p q (p 0) (q 0) hp'' hq'' hd i r s
      omega
    have haI := (pfaffianVectorTransform_integral_iff_span v _ g h).mp haInt
    rw [hgE,hhE] at haI
    have hI := matrixSpanTransform_integral_of_congruent v
      (pfaffianCoordinateMatrices (fun i=>(a i:LocalField v)))
      (pfaffianCoordinateMatrices (fun i=>(b i:LocalField v)))
      p q U V W X hU hV hW hX j (pfaffianTensor_congruent v a b j he) hw haI
    rw [← hgE,← hhE] at hI
    exact ⟨g,h,hdet,(pfaffianVectorTransform_integral_iff_span v _ g h).mpr hI,rfl⟩
  intro v a b ha j hj he
  have hprec : pfaffianDiscriminantOrder v a<j := by nlinarith
  have hcon := integralPolynomialValue_congruent v pfaffianDiscriminantPolynomial a b j he
  obtain ⟨hb,hν⟩ := localNatOrder_eq_of_congruent v ha j hprec hcon
  have hJ : 3*(N*pfaffianDiscriminantOrder v a)≤j := by nlinarith
  refine Set.Subset.antisymm (hforward v a b ha j hJ he) ?_
  apply hforward v b a hb j ?_ (localVectorCongruent_symm v he)
  change pfaffianDiscriminantOrder v b=pfaffianDiscriminantOrder v a at hν
  rw [hν]
  exact hJ

end SelmerRank
