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

theorem pfaffianIntegralPolynomialValue (a : Fin 50→LocalIntegers v) :
    (integralPolynomialValue v pfaffianDiscriminantPolynomial a:LocalField v)=
      pfaffianDiscriminant (fun i=>(a i:LocalField v)) := by
  change (LocalIntegers v).subtype (MvPolynomial.eval₂ (Int.castRingHom (LocalIntegers v)) a
    pfaffianDiscriminantPolynomial)=_
  rw [MvPolynomial.hom_eval₂,show (LocalIntegers v).subtype.comp (Int.castRingHom (LocalIntegers v))=
    Int.castRingHom (LocalField v) from Subsingleton.elim _ _,MvPolynomial.eval₂_eq_eval_map,
    pfaffianDiscriminantPolynomial_eval]
  rfl

def pfaffianDiscriminantOrder (a : Fin 50→LocalIntegers v) : ℕ :=
  localNatOrder v (integralPolynomialValue v pfaffianDiscriminantPolynomial a)

def admissiblePfaffianCosets (a : Fin 50→LocalIntegers v) :
    Set (LocalProjectiveMatrixCoset v 5×LocalProjectiveMatrixCoset v 5) :=
  {p | ∃ (g : Matrix (Fin 5) (Fin 5) (LocalField v)) (h : Matrix (Fin 5) (Fin 5) (LocalField v)),
    g.det*h.det^2=1 ∧ localVectorIntegral v (pfaffianVectorTransform (fun i=>(a i:LocalField v)) g h) ∧
      (Quotient.mk (localProjectiveMatrixSetoid v 5) g,Quotient.mk (localProjectiveMatrixSetoid v 5) h)=p}

theorem pfaffianDiscriminantOrder_localGL (hInv : FisherPfaffianRelativeInvariantInput) (a : Fin 50→LocalIntegers v)
    (g : Matrix (Fin 5) (Fin 5) (LocalField v)) (h : Matrix (Fin 5) (Fin 5) (LocalField v))
    (hg : localGL v g) (hh : localGL v h) :
    let b : Fin 50→LocalIntegers v := fun i=>⟨pfaffianVectorTransform (fun j=>(a j:LocalField v)) g h i,
      pfaffianVectorTransform_localIntegral v _ (fun j=>(a j).property) g h hg hh i⟩
    localValuation v (integralPolynomialValue v pfaffianDiscriminantPolynomial b:LocalField v)=
      localValuation v (integralPolynomialValue v pfaffianDiscriminantPolynomial a:LocalField v) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  dsimp only
  rw [pfaffianIntegralPolynomialValue,pfaffianIntegralPolynomialValue,
    hInv (LocalField v) _ _ _ (localGL_det_ne_zero v hg) (localGL_det_ne_zero v hh)]
  rw [map_mul,map_pow,map_mul,map_pow,hg.2,hh.2,one_pow,mul_one,one_pow,one_mul]

/-- Uniform integer Cartan decomposition for every actual admissible
character-one pair. The exponents are monotone and their differences
are bounded by the discriminant order. -/
theorem admissiblePfaffianCartan (hs : PfaffianFiniteDiagonalStabilizerInput) (hInv : FisherPfaffianRelativeInvariantInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 50→LocalIntegers v)
      (_ha : integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0)
      (g : Matrix (Fin 5) (Fin 5) (LocalField v)) (h : Matrix (Fin 5) (Fin 5) (LocalField v)),
      g.det*h.det^2=1→localVectorIntegral v (pfaffianVectorTransform (fun i=>(a i:LocalField v)) g h)→
      ∃ (p : Fin 5→ℤ) (q : Fin 5→ℤ),Monotone p ∧ Monotone q ∧
        (∑ i,p i)+2*(∑ i,q i)=0 ∧
        (∀ i,p i-p 0≤(C*pfaffianDiscriminantOrder v a:ℕ)) ∧
        (∀ i,q i-q 0≤(C*pfaffianDiscriminantOrder v a:ℕ)) ∧
        ∃ (U V : Matrix (Fin 5) (Fin 5) (LocalField v)) (W X : Matrix (Fin 5) (Fin 5) (LocalField v)),
          localGL v U ∧ localGL v V ∧ localGL v W ∧ localGL v X ∧
          g=U*localIntegerCartanDiagonal v p*V ∧ h=W*localIntegerCartanDiagonal v q*X := by
  obtain ⟨C,hC,hBound⟩ := pfaffianCartan_difference_bound (K:=K) hs hInv.diagonal
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨N,by exact_mod_cast hC.trans hN,?_⟩
  intro v a ha g h hdet harr
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have hg : g.det≠0 := by intro hz; rw [hz,zero_mul] at hdet; exact zero_ne_one hdet
  have hh : h.det≠0 := by intro hz; rw [hz,zero_pow (by decide),mul_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨p,hp,U,V,hU,hV,hgE⟩ := localMatrix_integer_cartan v g hg
  obtain ⟨q,hq,W,X,hW,hX,hhE⟩ := localMatrix_integer_cartan v h hh
  have hsum : (∑ i,p i)+2*(∑ i,q i)=0 := by
    have he := localIntegerCartan_det_constraint v (k:=2) p q U V W X hU hV hW hX
      (by rw [← hgE,← hhE]; exact hdet)
    simpa using he
  let b : Fin 50→LocalIntegers v := fun i=>⟨pfaffianVectorTransform (fun j=>(a j:LocalField v)) U W i,
    pfaffianVectorTransform_localIntegral v _ (fun j=>(a j).property) U W hU hW i⟩
  have hν : localValuation v (integralPolynomialValue v pfaffianDiscriminantPolynomial b:LocalField v)=
      localValuation v (integralPolynomialValue v pfaffianDiscriminantPolynomial a:LocalField v) :=
    pfaffianDiscriminantOrder_localGL v hInv a U W hU hW
  have hb : integralPolynomialValue v pfaffianDiscriminantPolynomial b≠0 := by
    intro hz
    rw [hz,ZeroMemClass.coe_zero,map_zero,eq_comm,(localValuation v).zero_iff] at hν
    exact ha (Subtype.ext hν)
  have hn : pfaffianDiscriminantOrder v b=pfaffianDiscriminantOrder v a := by
    unfold pfaffianDiscriminantOrder localNatOrder
    rw [hν]
  have hdiag : localVectorIntegral v (pfaffianVectorTransform (fun j=>(b j:LocalField v))
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) := by
    apply (pfaffianVectorTransform_localIntegral_iff v _ V X hV hX).mp
    change localVectorIntegral v (pfaffianVectorTransform
      (pfaffianVectorTransform (pfaffianVectorTransform (fun j=>(a j:LocalField v)) U W)
      (localIntegerCartanDiagonal v p) (localIntegerCartanDiagonal v q)) V X)
    rw [pfaffianVectorTransform_mul,pfaffianVectorTransform_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← hgE,← hhE]
    exact harr
  have hdiag' (i : Fin 50) : localValuation v (pfaffianDiagonalCoordinates
      (fun k=>localUniformizerIntPow v (p k),fun k=>localUniformizerIntPow v (q k))
      (fun k=>(b k:LocalField v)) i)≤1 := by
    have he := hdiag i
    rw [localIntegerCartanDiagonal,localIntegerCartanDiagonal,pfaffianVectorTransform_diagonal] at he
    exact he
  have hB := hBound v b hb p q hsum hdiag'
  change ∀ j,|(pfaffianCartanDifferences p q j:ℚ)|≤C*pfaffianDiscriminantOrder v b at hB
  rw [hn] at hB
  have hB' (j : Fin 4⊕Fin 4) : |(pfaffianCartanDifferences p q j:ℚ)|≤(N:ℚ)*pfaffianDiscriminantOrder v a :=
    (hB j).trans (mul_le_mul_of_nonneg_right hN.le (by positivity))
  have hp' (i : Fin 5) : p i-p 0≤(N*pfaffianDiscriminantOrder v a:ℕ) := by
    cases i using Fin.cases with
    | zero => simp; positivity
    | succ j =>
      have h := (le_abs_self _).trans (hB' (Sum.inl j))
      exact_mod_cast (show (p j.succ-p 0:ℤ)≤(N*pfaffianDiscriminantOrder v a:ℕ) by exact_mod_cast h)
  have hq' (i : Fin 5) : q i-q 0≤(N*pfaffianDiscriminantOrder v a:ℕ) := by
    cases i using Fin.cases with
    | zero => simp; positivity
    | succ j =>
      have h := (le_abs_self _).trans (hB' (Sum.inr j))
      exact_mod_cast (show (q j.succ-q 0:ℤ)≤(N*pfaffianDiscriminantOrder v a:ℕ) by exact_mod_cast h)
  exact ⟨p,q,hp,hq,hsum,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩

theorem admissiblePfaffianCosets_bounded (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianRelativeInvariantInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 50→LocalIntegers v)
      (_ha : integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0),
      ∀ s∈admissiblePfaffianCosets v a,
      s.1∈boundedLocalProjectiveMatrixCosets v 5 (C*pfaffianDiscriminantOrder v a) ∧
      s.2∈boundedLocalProjectiveMatrixCosets v 5 (C*pfaffianDiscriminantOrder v a) := by
  obtain ⟨C,hC,h⟩ := admissiblePfaffianCartan (K:=K) hs hInv
  refine ⟨C,hC,?_⟩
  intro v a ha s hs
  obtain ⟨g,h',hdet,harr,rfl⟩ := hs
  obtain ⟨p,q,hp,hq,_,hp',hq',U,V,W,X,hU,hV,hW,hX,hgE,hhE⟩ := h v a ha g h' hdet harr
  rw [hgE,hhE]
  exact ⟨localIntegerCartan_bounded_coset v p hp U V hU hV hp',
    localIntegerCartan_bounded_coset v q hq W X hW hX hq'⟩

theorem admissiblePfaffianCosets_card (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianRelativeInvariantInput) :
    ∃ C : ℕ,0<C ∧ ∀ (v : FinitePrime K) (a : Fin 50→LocalIntegers v),
      integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0→
      Finite (admissiblePfaffianCosets v a) ∧ Nat.card (admissiblePfaffianCosets v a)≤
        v.asIdeal.absNorm^(C*pfaffianDiscriminantOrder v a) := by
  obtain ⟨C,hC,h⟩ := admissiblePfaffianCosets_bounded (K:=K) hs hInv
  refine ⟨60*C,by positivity,?_⟩
  intro v a ha
  have he := localPairProjectiveCosets_card v 5 5 (C*pfaffianDiscriminantOrder v a)
    (admissiblePfaffianCosets v a) (h v a ha)
  simpa only [show (5+5*5+5+5*5)*(C*pfaffianDiscriminantOrder v a)=60*C*pfaffianDiscriminantOrder v a by ring] using he

theorem admissiblePfaffianCosets_good_card (hs : PfaffianFiniteDiagonalStabilizerInput)
    (hInv : FisherPfaffianRelativeInvariantInput)
    (a : Fin 50→LocalIntegers v) (ha : integralPolynomialValue v pfaffianDiscriminantPolynomial a≠0)
    (hν : pfaffianDiscriminantOrder v a=0) :
    Nat.card (admissiblePfaffianCosets v a)=1 := by
  obtain ⟨C,_,h⟩ := admissiblePfaffianCosets_card (K:=K) hs hInv
  obtain ⟨hfin,hcount⟩ := h v a ha
  let := hfin
  let : Nonempty (admissiblePfaffianCosets v a) := ⟨⟨
    (Quotient.mk (localProjectiveMatrixSetoid v 5) 1,Quotient.mk (localProjectiveMatrixSetoid v 5) 1),
    ⟨1,1,by simp,by rw [pfaffianVectorTransform_one]; exact fun i=>(a i).property,rfl⟩⟩⟩
  rw [hν,mul_zero,pow_zero] at hcount
  exact le_antisymm hcount Nat.card_pos

end SelmerRank
