import SelmerRank.PfaffianSmoothSLOrbits
import SelmerRank.PfaffianLocalCartan

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F]

/-- The actual invariant pair is unchanged by every character-one
pair of matrices, including nonintegral pairs. -/
theorem pfaffianVectorTransform_invariants (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) (a : Fin 50→F)
    (g : Matrix (Fin 5) (Fin 5) F) (h : Matrix (Fin 5) (Fin 5) F)
    (hd : g.det*h.det^2=1) :
    let b := pfaffianVectorTransform a g h
    (pfaffianActualInvariantPair hD N₀).evalA b=(pfaffianActualInvariantPair hD N₀).evalA a ∧
      (pfaffianActualInvariantPair hD N₀).evalB b=(pfaffianActualInvariantPair hD N₀).evalB a := by
  have he := pfaffianActualInvariantPair_relative hInv hD N₀ a g h
  dsimp only at he
  rw [pfaffianMatrixCharacter,hd,one_pow,one_pow,one_mul,one_mul,pfaffianActionMatrix_field] at he
  exact he

/-- Two character-one representations of the same vector differ on
the left by an actual stabilizer pair. -/
theorem pfaffian_sameArrival_stabilizer [CharZero F] (a : Fin 50→F)
    (g g' : Matrix (Fin 5) (Fin 5) F) (h h' : Matrix (Fin 5) (Fin 5) F)
    (hd : g.det*h.det^2=1) (hd' : g'.det*h'.det^2=1)
    (he : pfaffianVectorTransform a g h=pfaffianVectorTransform a g' h') :
    ∃ s : Matrix (Fin 5) (Fin 5) F,∃ t : Matrix (Fin 5) (Fin 5) F,
      s.det*t.det^2=1 ∧ pfaffianVectorTransform a s t=a ∧ g=s*g' ∧ h=t*h' := by
  have hg' : IsUnit g'.det := isUnit_iff_ne_zero.mpr (fun hz=>by rw [hz,zero_mul] at hd'; exact zero_ne_one hd')
  have hh' : IsUnit h'.det := isUnit_iff_ne_zero.mpr (fun hz=>by rw [hz,zero_pow (by decide),mul_zero] at hd'; exact zero_ne_one hd')
  refine ⟨g*g'⁻¹,h*h'⁻¹,?_,?_,?_,?_⟩
  · have hprod : g'⁻¹.det*g'.det=1 := Matrix.det_nonsing_inv_mul_det _ hg'
    have hprod' : h'⁻¹.det*h'.det=1 := Matrix.det_nonsing_inv_mul_det _ hh'
    rw [det_mul,det_mul,mul_pow,show g.det*g'⁻¹.det*(h.det^2*h'⁻¹.det^2)=
      (g.det*h.det^2)*(g'⁻¹.det*h'⁻¹.det^2) by ring,hd,one_mul]
    calc
      _ = (g'⁻¹.det*h'⁻¹.det^2)*(g'.det*h'.det^2) := by rw [hd',mul_one]
      _ = (g'⁻¹.det*g'.det)*(h'⁻¹.det*h'.det)^2 := by ring
      _ = 1 := by rw [hprod,hprod',one_pow,one_mul]
  · rw [←pfaffianVectorTransform_mul,he,pfaffianVectorTransform_mul,
      Matrix.mul_nonsing_inv _ hg',Matrix.mul_nonsing_inv _ hh',pfaffianVectorTransform_one]
  · exact (Matrix.nonsing_inv_mul_cancel_right _ _ hg').symm
  · exact (Matrix.nonsing_inv_mul_cancel_right _ _ hh').symm

variable {K : Type} [Field K] [NumberField K]

/-- The finite projective stabilizer list is an explicit input.
Each smooth integral orbit contributes at most its cardinality to the
actual projective local coset count. -/
theorem pfaffian_smoothCosetFamily_count (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ,∀ (v : FinitePrime K),
      (30:LocalResidue v)≠0 → (1296:LocalResidue v)≠0 → (46656:LocalResidue v)≠0 →
      N<Nat.card (LocalResidue v) →
      ∀ {O S : Type} [Fintype O] [Fintype S]
      (a : Fin 50→LocalIntegers v)
      (g : O→Matrix (Fin 5) (Fin 5) (LocalField v))
      (h : O→Matrix (Fin 5) (Fin 5) (LocalField v))
      (b : O→Fin 50→LocalIntegers v)
      (G : S→Matrix (Fin 5) (Fin 5) (LocalField v))
      (H : S→Matrix (Fin 5) (Fin 5) (LocalField v)),
      (∀ o,(g o).det*(h o).det^2=1) →
      (∀ o,pfaffianVectorTransform ((LocalIntegers v).subtype ∘ a) (g o) (h o)=
        (LocalIntegers v).subtype ∘ b o) →
      (∀ o,(pfaffianScaledDiscriminantData hD).eval (IsLocalRing.residue (LocalIntegers v) ∘ b o)=0 ∧
        ¬(pfaffianScaledDiscriminantData hD).singular (IsLocalRing.residue (LocalIntegers v) ∘ b o)) →
      Function.Injective (fun o=>(Quotient.mk (localProjectiveMatrixSetoid v 5) (g o),
        Quotient.mk (localProjectiveMatrixSetoid v 5) (h o))) →
      (∀ s t,s.det*t.det^2=1→pfaffianVectorTransform ((LocalIntegers v).subtype ∘ a) s t=
        (LocalIntegers v).subtype ∘ a→∃ i : S,∃ z w : LocalField v,
          z≠0 ∧ w≠0 ∧ s=z • G i ∧ t=w • H i) →
      Fintype.card O≤C*Fintype.card S := by
  obtain ⟨C,N,hCN⟩ := pfaffian_smoothSLOrbit_count (K:=K) hInv hD N₀
  refine ⟨C,N,?_⟩
  intro v hu hA hB hq O S _ _ a g h b G H hd he hs hinj hstab
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let φ := (LocalIntegers v).subtype
  let I := (pfaffianActualInvariantPair hD N₀)
  have hI (o : O) : I.evalA (b o)=I.evalA a ∧ I.evalB (b o)=I.evalB a := by
    have hx := pfaffianVectorTransform_invariants hInv hD N₀ (φ ∘ a) (g o) (h o) (hd o)
    dsimp only at hx
    rw [he o] at hx
    constructor
    · apply Subtype.ext
      change φ (I.evalA (b o))=φ (I.evalA a)
      rw [I.evalA_map,I.evalA_map]
      exact hx.1
    · apply Subtype.ext
      change φ (I.evalB (b o))=φ (I.evalB a)
      rw [I.evalB_map,I.evalB_map]
      exact hx.2
  let R : Setoid O := {
    r := fun o o'=>pfaffianIntegralSLOrbit v (b o) (b o')
    iseqv := ⟨fun o=>pfaffianIntegralSLOrbit_refl v _,
      fun hr=>pfaffianIntegralSLOrbit_symm v hr,fun hr ht=>pfaffianIntegralSLOrbit_trans v hr ht⟩ }
  let Q := Quotient R
  let : Fintype Q := Fintype.ofFinite _
  let q : O→Q := Quotient.mk R
  let r : Q→O := Quotient.out
  have hr (c : Q) : q (r c)=c := Quotient.out_eq c
  have hcard : Fintype.card Q≤C := by
    apply hCN v hu hA hB hq (fun c=>b (r c)) (I.evalA a) (I.evalB a) (fun c=>hI (r c))
      (fun c=>hs (r c))
    intro c c' hne hrel
    apply hne
    rw [←hr c,←hr c']
    exact Quotient.sound hrel
  have hrel (o : O) : pfaffianIntegralSLOrbit v (b (r (q o))) (b o) :=
    Quotient.exact (hr (q o))
  choose U W hU hW hdU hdW hUW using hrel
  let g₀ (o : O) := g (r (q o))*U o
  let h₀ (o : O) := h (r (q o))*W o
  have hd₀ (o : O) : (g₀ o).det*(h₀ o).det^2=1 := by
    dsimp [g₀,h₀]
    rw [det_mul,det_mul,hdU o,hdW o,mul_one,mul_one,hd]
  have he₀ (o : O) : pfaffianVectorTransform (φ ∘ a) (g₀ o) (h₀ o)=φ ∘ b o := by
    dsimp [g₀,h₀]
    rw [←pfaffianVectorTransform_mul,he,hUW]
  have hSt (o : O) := pfaffian_sameArrival_stabilizer (φ ∘ a) (g o) (g₀ o) (h o) (h₀ o)
    (hd o) (hd₀ o) ((he o).trans (he₀ o).symm)
  choose s t hdt hst hsg hth using hSt
  choose i z w hz hw hsi hti using fun o=>hstab (s o) (t o) (hdt o) (hst o)
  let code (o : O) : Q×S := (q o,i o)
  have hgcos (o : O) : Quotient.mk (localProjectiveMatrixSetoid v 5) (G (i o)*g (r (q o)))=
      Quotient.mk (localProjectiveMatrixSetoid v 5) (g o) := by
    apply Quotient.sound
    refine ⟨z o,hz o,U o,hU o,?_⟩
    rw [hsg o,hsi o]
    dsimp [g₀]
    rw [Matrix.smul_mul,Matrix.mul_assoc]
  have hhcos (o : O) : Quotient.mk (localProjectiveMatrixSetoid v 5) (H (i o)*h (r (q o)))=
      Quotient.mk (localProjectiveMatrixSetoid v 5) (h o) := by
    apply Quotient.sound
    refine ⟨w o,hw o,W o,hW o,?_⟩
    rw [hth o,hti o]
    dsimp [h₀]
    rw [Matrix.smul_mul,Matrix.mul_assoc]
  have hi : Function.Injective code := by
    intro o o' hcode
    have hq' : q o=q o' := congrArg Prod.fst hcode
    have hi' : i o=i o' := congrArg Prod.snd hcode
    apply hinj
    apply Prod.ext
    · change Quotient.mk (localProjectiveMatrixSetoid v 5) (g o)=
        Quotient.mk (localProjectiveMatrixSetoid v 5) (g o')
      rw [←hgcos o,←hgcos o',hq',hi']
    · change Quotient.mk (localProjectiveMatrixSetoid v 5) (h o)=
        Quotient.mk (localProjectiveMatrixSetoid v 5) (h o')
      rw [←hhcos o,←hhcos o',hq',hi']
  exact (Fintype.card_le_of_injective code hi).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ hcard)

end SelmerRank


namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def smoothAdmissiblePfaffianCosets (hD : FisherPfaffianDiscriminantInput) (a : Fin 50→LocalIntegers v) :
    Set (LocalProjectiveMatrixCoset v 5×LocalProjectiveMatrixCoset v 5) :=
  {p | ∃ (g : Matrix (Fin 5) (Fin 5) (LocalField v))
      (h : Matrix (Fin 5) (Fin 5) (LocalField v)) (b : Fin 50→LocalIntegers v),
    g.det*h.det^2=1 ∧ pfaffianVectorTransform ((LocalIntegers v).subtype ∘ a) g h=
      (LocalIntegers v).subtype ∘ b ∧
    (pfaffianScaledDiscriminantData hD).eval (IsLocalRing.residue (LocalIntegers v) ∘ b)=0 ∧
    ¬(pfaffianScaledDiscriminantData hD).singular (IsLocalRing.residue (LocalIntegers v) ∘ b) ∧
    (Quotient.mk (localProjectiveMatrixSetoid v 5) g,
      Quotient.mk (localProjectiveMatrixSetoid v 5) h)=p}

theorem smoothAdmissiblePfaffianCosets_subset (hD : FisherPfaffianDiscriminantInput) (a : Fin 50→LocalIntegers v) :
    smoothAdmissiblePfaffianCosets v hD a⊆admissiblePfaffianCosets v a := by
  rintro p ⟨g,h,b,hd,he,_,_,hp⟩
  refine ⟨g,h,hd,?_,hp⟩
  intro i
  change localValuation v (pfaffianVectorTransform ((LocalIntegers v).subtype ∘ a) g h i)≤1
  rw [congrFun he i]
  exact (b i).property

/-- Actual smooth admissible projective cosets have a uniform count,
given a bounded projective stabilizer list and the previously used
finite diagonal stabilizer input. -/
theorem smoothAdmissiblePfaffianCosets_card (hs : PfaffianFiniteDiagonalStabilizerInput) (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (30:LocalResidue w)≠0 → (1296:LocalResidue w)≠0 → (46656:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 50→LocalIntegers w),
      integralPolynomialValue w pfaffianDiscriminantPolynomial a≠0 →
      ∀ {S : Type} [Fintype S]
      (G : S→Matrix (Fin 5) (Fin 5) (LocalField w))
      (H : S→Matrix (Fin 5) (Fin 5) (LocalField w)),
      (∀ s t,s.det*t.det^2=1→pfaffianVectorTransform ((LocalIntegers w).subtype ∘ a) s t=
        (LocalIntegers w).subtype ∘ a→∃ i : S,∃ z z' : LocalField w,
          z≠0 ∧ z'≠0 ∧ s=z • G i ∧ t=z' • H i) →
      Finite (smoothAdmissiblePfaffianCosets w hD a) ∧
      Nat.card (smoothAdmissiblePfaffianCosets w hD a)≤C*Fintype.card S := by
  obtain ⟨C,N,hCN⟩ := pfaffian_smoothCosetFamily_count (K:=K) hInv hD N₀
  obtain ⟨_,_,hfin⟩ := admissiblePfaffianCosets_card (K:=K) hs hInv
  refine ⟨C,N,?_⟩
  intro w hu hA hB hq a ha S _ G H hstab
  let O := smoothAdmissiblePfaffianCosets w hD a
  let : Finite (admissiblePfaffianCosets w a) := (hfin w a ha).1
  let : Finite O := Finite.of_injective
    (fun p : O=>(⟨p.val,smoothAdmissiblePfaffianCosets_subset w hD a p.property⟩ :
      admissiblePfaffianCosets w a)) (fun _ _ h=>Subtype.ext (congrArg (fun p : admissiblePfaffianCosets w a=>p.val) h))
  let : Fintype O := Fintype.ofFinite _
  choose g h b hd he hz hreg hp using fun p : O=>p.property
  have hinj : Function.Injective (fun p=>(Quotient.mk (localProjectiveMatrixSetoid w 5) (g p),
      Quotient.mk (localProjectiveMatrixSetoid w 5) (h p))) := by
    intro p p' heq
    change (Quotient.mk (localProjectiveMatrixSetoid w 5) (g p),
      Quotient.mk (localProjectiveMatrixSetoid w 5) (h p)) =
      (Quotient.mk (localProjectiveMatrixSetoid w 5) (g p'),
      Quotient.mk (localProjectiveMatrixSetoid w 5) (h p')) at heq
    rw [hp p,hp p'] at heq
    exact Subtype.ext heq
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hCN w hu hA hB hq a g h b G H hd he (fun p=>⟨hz p,hreg p⟩) hinj hstab

end SelmerRank
