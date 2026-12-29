import SelmerRank.LocalIntegerCartan
import SelmerRank.MatrixSpanLocalIntegral
import SelmerRank.LocalPairProjectiveCount

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quadricIntegralPolynomialValue (a : Fin 20→LocalIntegers v) :
    (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a:LocalField v)=
      quadricDiscriminant (fun i=>(a i:LocalField v)) := by
  change (LocalIntegers v).subtype (MvPolynomial.eval₂ (Int.castRingHom (LocalIntegers v)) a
    (quadricDiscriminantPolynomial ℤ))=_
  rw [MvPolynomial.hom_eval₂,show (LocalIntegers v).subtype.comp (Int.castRingHom (LocalIntegers v))=
    Int.castRingHom (LocalField v) from Subsingleton.elim _ _,MvPolynomial.eval₂_eq_eval_map,
    quadricDiscriminantPolynomial_map,quadricDiscriminantPolynomial_eval]
  rfl

def quadricDiscriminantOrder (a : Fin 20→LocalIntegers v) : ℕ :=
  localNatOrder v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a)

def admissibleQuadricCosets (a : Fin 20→LocalIntegers v) :
    Set (LocalProjectiveMatrixCoset v 2×LocalProjectiveMatrixCoset v 4) :=
  {p | ∃ (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)),
    g.det*h.det=1 ∧ localVectorIntegral v (quadricVectorTransform (fun i=>(a i:LocalField v)) g h) ∧
      (Quotient.mk (localProjectiveMatrixSetoid v 2) g,Quotient.mk (localProjectiveMatrixSetoid v 4) h)=p}

theorem quadricDiscriminantOrder_localGL (a : Fin 20→LocalIntegers v)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v))
    (hg : localGL v g) (hh : localGL v h) :
    let b : Fin 20→LocalIntegers v := fun i=>⟨quadricVectorTransform (fun j=>(a j:LocalField v)) g h i,
      quadricVectorTransform_localIntegral v _ (fun j=>(a j).property) g h hg hh i⟩
    localValuation v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) b:LocalField v)=
      localValuation v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a:LocalField v) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  dsimp only
  rw [quadricIntegralPolynomialValue,quadricIntegralPolynomialValue,
    quadricVectorTransform_relative_discriminant _ _ _ (localGL_det_ne_zero v hg)]
  rw [map_mul,map_pow,map_mul,hg.2,hh.2,mul_one,one_pow,one_mul]

/-- Uniform integer Cartan decomposition for every actual admissible
character-one pair. The exponents are monotone and their differences
are bounded by the discriminant order. -/
theorem admissibleQuadricCartan (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 20→LocalIntegers v)
      (_ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0)
      (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (h : Matrix (Fin 4) (Fin 4) (LocalField v)),
      g.det*h.det=1→localVectorIntegral v (quadricVectorTransform (fun i=>(a i:LocalField v)) g h)→
      ∃ (p : Fin 2→ℤ) (q : Fin 4→ℤ),Monotone p ∧ Monotone q ∧
        (∑ i,p i)+(∑ i,q i)=0 ∧
        (∀ i,p i-p 0≤(C*quadricDiscriminantOrder v a:ℕ)) ∧
        (∀ i,q i-q 0≤(C*quadricDiscriminantOrder v a:ℕ)) ∧
        ∃ (U V : Matrix (Fin 2) (Fin 2) (LocalField v)) (W X : Matrix (Fin 4) (Fin 4) (LocalField v)),
          localGL v U ∧ localGL v V ∧ localGL v W ∧ localGL v X ∧
          g=U*localIntegerCartanDiagonal v p*V ∧ h=W*localIntegerCartanDiagonal v q*X := by
  obtain ⟨C,hC,hBound⟩ := quadricCartan_difference_bound (K:=K) hs
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨N,by exact_mod_cast hC.trans hN,?_⟩
  intro v a ha g h hdet harr
  have hg : g.det≠0 := by intro hz; rw [hz,zero_mul] at hdet; exact zero_ne_one hdet
  have hh : h.det≠0 := by intro hz; rw [hz,mul_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨p,hp,U,V,hU,hV,hgE⟩ := localMatrix_integer_cartan v g hg
  obtain ⟨q,hq,W,X,hW,hX,hhE⟩ := localMatrix_integer_cartan v h hh
  have hsum : (∑ i,p i)+(∑ i,q i)=0 := by
    have he := localIntegerCartan_det_constraint v (k:=1) p q U V W X hU hV hW hX
      (by rw [← hgE,← hhE,pow_one]; exact hdet)
    simpa using he
  let b : Fin 20→LocalIntegers v := fun i=>⟨quadricVectorTransform (fun j=>(a j:LocalField v)) U W i,
    quadricVectorTransform_localIntegral v _ (fun j=>(a j).property) U W hU hW i⟩
  have hν : localValuation v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) b:LocalField v)=
      localValuation v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a:LocalField v) :=
    quadricDiscriminantOrder_localGL v a U W hU hW
  have hb : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) b≠0 := by
    intro hz
    rw [hz,ZeroMemClass.coe_zero,map_zero,eq_comm,(localValuation v).zero_iff] at hν
    exact ha (Subtype.ext hν)
  have hn : quadricDiscriminantOrder v b=quadricDiscriminantOrder v a := by
    unfold quadricDiscriminantOrder localNatOrder
    rw [hν]
  have hdiag : localVectorIntegral v (quadricVectorTransform (fun j=>(b j:LocalField v))
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) := by
    apply (quadricVectorTransform_localIntegral_iff v _ V X hV hX).mp
    change localVectorIntegral v (quadricVectorTransform
      (quadricVectorTransform (quadricVectorTransform (fun j=>(a j:LocalField v)) U W)
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) V X)
    rw [quadricVectorTransform_mul,quadricVectorTransform_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← hgE,← hhE]
    exact harr
  have hdiag' (i : Fin 20) : localValuation v (quadricDiagonalCoordinates
      (fun k=>localUniformizerIntPow v (p k),fun k=>localUniformizerIntPow v (q k))
      (fun k=>(b k:LocalField v)) i)≤1 := by
    have he := hdiag i
    rw [localIntegerCartanDiagonal,localIntegerCartanDiagonal,quadricVectorTransform_diagonal] at he
    exact he
  have hB := hBound v b hb p q hsum hdiag'
  change ∀ j,|(quadricCartanDifferences p q j:ℚ)|≤C*quadricDiscriminantOrder v b at hB
  rw [hn] at hB
  have hB' (j : Fin 1⊕Fin 3) : |(quadricCartanDifferences p q j:ℚ)|≤(N:ℚ)*quadricDiscriminantOrder v a :=
    (hB j).trans (mul_le_mul_of_nonneg_right hN.le (by positivity))
  have hp' (i : Fin 2) : p i-p 0≤(N*quadricDiscriminantOrder v a:ℕ) := by
    cases i using Fin.cases with
    | zero => simp; positivity
    | succ j =>
      have h := (le_abs_self _).trans (hB' (Sum.inl j))
      exact_mod_cast (show (p j.succ-p 0:ℤ)≤(N*quadricDiscriminantOrder v a:ℕ) by exact_mod_cast h)
  have hq' (i : Fin 4) : q i-q 0≤(N*quadricDiscriminantOrder v a:ℕ) := by
    cases i using Fin.cases with
    | zero => simp; positivity
    | succ j =>
      have h := (le_abs_self _).trans (hB' (Sum.inr j))
      exact_mod_cast (show (q j.succ-q 0:ℤ)≤(N*quadricDiscriminantOrder v a:ℕ) by exact_mod_cast h)
  exact ⟨p,q,hp,hq,hsum,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩

theorem admissibleQuadricCosets_bounded (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 20→LocalIntegers v)
      (_ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0),
      ∀ s∈admissibleQuadricCosets v a,
      s.1∈boundedLocalProjectiveMatrixCosets v 2 (C*quadricDiscriminantOrder v a) ∧
      s.2∈boundedLocalProjectiveMatrixCosets v 4 (C*quadricDiscriminantOrder v a) := by
  obtain ⟨C,hC,h⟩ := admissibleQuadricCartan (K:=K) hs
  refine ⟨C,hC,?_⟩
  intro v a ha s hs
  obtain ⟨g,h',hdet,harr,rfl⟩ := hs
  obtain ⟨p,q,hp,hq,_,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩ := h v a ha g h' hdet harr
  rw [hgE,hhE]
  exact ⟨localIntegerCartan_bounded_coset v p hp U V hU hV hp',
    localIntegerCartan_bounded_coset v q hq W X hW hX hq'⟩

theorem admissibleQuadricCosets_card (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 20→LocalIntegers v),
      integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0→
      Finite (admissibleQuadricCosets v a) ∧ Nat.card (admissibleQuadricCosets v a)≤
        v.asIdeal.absNorm^(C*quadricDiscriminantOrder v a) := by
  obtain ⟨C,hC,h⟩ := admissibleQuadricCosets_bounded (K:=K) hs
  refine ⟨26*C,by positivity,?_⟩
  intro v a ha
  have he := localPairProjectiveCosets_card v 2 4 (C*quadricDiscriminantOrder v a)
    (admissibleQuadricCosets v a) (h v a ha)
  simpa only [show (2+2*2+4+4*4)*(C*quadricDiscriminantOrder v a)=26*C*quadricDiscriminantOrder v a by ring] using he

theorem admissibleQuadricCosets_good_card (hs : QuadricFiniteDiagonalStabilizerInput)
    (a : Fin 20→LocalIntegers v) (ha : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) a≠0)
    (hν : quadricDiscriminantOrder v a=0) :
    Nat.card (admissibleQuadricCosets v a)=1 := by
  obtain ⟨C,_,h⟩ := admissibleQuadricCosets_card (K:=K) hs
  obtain ⟨hfin,hcount⟩ := h v a ha
  let := hfin
  let : Nonempty (admissibleQuadricCosets v a) := ⟨⟨
    (Quotient.mk (localProjectiveMatrixSetoid v 2) 1,Quotient.mk (localProjectiveMatrixSetoid v 4) 1),
    ⟨1,1,by simp,by rw [quadricVectorTransform_one]; exact fun i=>(a i).property,rfl⟩⟩⟩
  rw [hν,mul_zero,pow_zero] at hcount
  exact le_antisymm hcount Nat.card_pos

end SelmerRank
