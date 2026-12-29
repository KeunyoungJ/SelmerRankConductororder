import SelmerRank.QuadricSmoothSLOrbits
import SelmerRank.QuadricLocalCartan

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open NumberField Matrix
open scoped Classical NumberField

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

/-- The actual invariant pair is unchanged by every character-one
pair of matrices, including nonintegral pairs. -/
theorem quadricVectorTransform_invariants (a : Fin 20→F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F)
    (hd : g.det*h.det=1) :
    let b := quadricVectorTransform a g h
    quadricDeltaStarInvariantPair.evalA b=quadricDeltaStarInvariantPair.evalA a ∧
      quadricDeltaStarInvariantPair.evalB b=quadricDeltaStarInvariantPair.evalB a := by
  let b := quadricVectorTransform a g h
  have he : quadricCoordinates b =
      quadricPairTransform (quadricCoordinates a).1 (quadricCoordinates a).2 g.transpose h := by
    change (quadricTensor b 0,quadricTensor b 1)=
      quadricPairTransform (quadricTensor a 0) (quadricTensor a 1) g.transpose h
    rw [matrixSpanTransform_quadric (quadricTensor a) g h,quadricVectorTransform_tensor]
  have hi := quadricPairTransform_invariants (quadricCoordinates a).1 (quadricCoordinates a).2
    g.transpose h (by rwa [det_transpose])
  change quadricDeltaStarInvariantPair.evalA b=quadricDeltaStarInvariantPair.evalA a ∧
    quadricDeltaStarInvariantPair.evalB b=quadricDeltaStarInvariantPair.evalB a
  rw [(quadricInvariantPair_eval b).1,(quadricInvariantPair_eval a).1,
    (quadricInvariantPair_eval b).2,(quadricInvariantPair_eval a).2,he,hi.1,hi.2]
  exact ⟨rfl,rfl⟩

/-- Two character-one representations of the same vector differ on
the left by an actual stabilizer pair. -/
theorem quadric_sameArrival_stabilizer (a : Fin 20→F)
    (g g' : Matrix (Fin 2) (Fin 2) F) (h h' : Matrix (Fin 4) (Fin 4) F)
    (hd : g.det*h.det=1) (hd' : g'.det*h'.det=1)
    (he : quadricVectorTransform a g h=quadricVectorTransform a g' h') :
    ∃ s : Matrix (Fin 2) (Fin 2) F,∃ t : Matrix (Fin 4) (Fin 4) F,
      s.det*t.det=1 ∧ quadricVectorTransform a s t=a ∧ g=s*g' ∧ h=t*h' := by
  have hg' : IsUnit g'.det := isUnit_iff_ne_zero.mpr (fun hz=>by rw [hz,zero_mul] at hd'; exact zero_ne_one hd')
  have hh' : IsUnit h'.det := isUnit_iff_ne_zero.mpr (fun hz=>by rw [hz,mul_zero] at hd'; exact zero_ne_one hd')
  refine ⟨g*g'⁻¹,h*h'⁻¹,?_,?_,?_,?_⟩
  · have hprod : g'⁻¹.det*g'.det=1 := Matrix.det_nonsing_inv_mul_det _ hg'
    have hprod' : h'⁻¹.det*h'.det=1 := Matrix.det_nonsing_inv_mul_det _ hh'
    rw [det_mul,det_mul,show g.det*g'⁻¹.det*(h.det*h'⁻¹.det)=
      (g.det*h.det)*(g'⁻¹.det*h'⁻¹.det) by ring,hd,one_mul]
    calc
      _ = (g'⁻¹.det*h'⁻¹.det)*(g'.det*h'.det) := by rw [hd',mul_one]
      _ = (g'⁻¹.det*g'.det)*(h'⁻¹.det*h'.det) := by ring
      _ = 1 := by rw [hprod,hprod',one_mul]
  · rw [←quadricVectorTransform_mul,he,quadricVectorTransform_mul,
      Matrix.mul_nonsing_inv _ hg',Matrix.mul_nonsing_inv _ hh',quadricVectorTransform_one]
  · exact (Matrix.nonsing_inv_mul_cancel_right _ _ hg').symm
  · exact (Matrix.nonsing_inv_mul_cancel_right _ _ hh').symm

variable {K : Type} [Field K] [NumberField K]

/-- The finite projective stabilizer list is an explicit input.
Each smooth integral orbit contributes at most its cardinality to the
actual projective local coset count. -/
theorem quadric_smoothCosetFamily_count :
    ∃ C N : ℕ,∀ (v : FinitePrime K),
      (24:LocalResidue v)≠0 → (331776:LocalResidue v)≠0 → (191102976:LocalResidue v)≠0 →
      N<Nat.card (LocalResidue v) →
      ∀ {O S : Type} [Fintype O] [Fintype S]
      (a : Fin 20→LocalIntegers v)
      (g : O→Matrix (Fin 2) (Fin 2) (LocalField v))
      (h : O→Matrix (Fin 4) (Fin 4) (LocalField v))
      (b : O→Fin 20→LocalIntegers v)
      (G : S→Matrix (Fin 2) (Fin 2) (LocalField v))
      (H : S→Matrix (Fin 4) (Fin 4) (LocalField v)),
      (∀ o,(g o).det*(h o).det=1) →
      (∀ o,quadricVectorTransform ((LocalIntegers v).subtype ∘ a) (g o) (h o)=
        (LocalIntegers v).subtype ∘ b o) →
      (∀ o,quadricDeltaStarData.eval (IsLocalRing.residue (LocalIntegers v) ∘ b o)=0 ∧
        ¬quadricDeltaStarData.singular (IsLocalRing.residue (LocalIntegers v) ∘ b o)) →
      Function.Injective (fun o=>(Quotient.mk (localProjectiveMatrixSetoid v 2) (g o),
        Quotient.mk (localProjectiveMatrixSetoid v 4) (h o))) →
      (∀ s t,s.det*t.det=1→quadricVectorTransform ((LocalIntegers v).subtype ∘ a) s t=
        (LocalIntegers v).subtype ∘ a→∃ i : S,∃ z w : LocalField v,
          z≠0 ∧ w≠0 ∧ s=z • G i ∧ t=w • H i) →
      Fintype.card O≤C*Fintype.card S := by
  obtain ⟨C,N,hCN⟩ := quadric_smoothSLOrbit_count (K:=K)
  refine ⟨C,N,?_⟩
  intro v hu hA hB hq O S _ _ a g h b G H hd he hs hinj hstab
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  let φ := (LocalIntegers v).subtype
  let I := quadricDeltaStarInvariantPair
  have hI (o : O) : I.evalA (b o)=I.evalA a ∧ I.evalB (b o)=I.evalB a := by
    have hx := quadricVectorTransform_invariants (φ ∘ a) (g o) (h o) (hd o)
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
    r := fun o o'=>quadricIntegralSLOrbit v (b o) (b o')
    iseqv := ⟨fun o=>quadricIntegralSLOrbit_refl v _,
      fun hr=>quadricIntegralSLOrbit_symm v hr,fun hr ht=>quadricIntegralSLOrbit_trans v hr ht⟩ }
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
  have hrel (o : O) : quadricIntegralSLOrbit v (b (r (q o))) (b o) :=
    Quotient.exact (hr (q o))
  choose U W hU hW hdU hdW hUW using hrel
  let g₀ (o : O) := g (r (q o))*U o
  let h₀ (o : O) := h (r (q o))*W o
  have hd₀ (o : O) : (g₀ o).det*(h₀ o).det=1 := by
    dsimp [g₀,h₀]
    rw [det_mul,det_mul,hdU o,hdW o,mul_one,mul_one,hd]
  have he₀ (o : O) : quadricVectorTransform (φ ∘ a) (g₀ o) (h₀ o)=φ ∘ b o := by
    dsimp [g₀,h₀]
    rw [←quadricVectorTransform_mul,he,hUW]
  have hSt (o : O) := quadric_sameArrival_stabilizer (φ ∘ a) (g o) (g₀ o) (h o) (h₀ o)
    (hd o) (hd₀ o) ((he o).trans (he₀ o).symm)
  choose s t hdt hst hsg hth using hSt
  choose i z w hz hw hsi hti using fun o=>hstab (s o) (t o) (hdt o) (hst o)
  let code (o : O) : Q×S := (q o,i o)
  have hgcos (o : O) : Quotient.mk (localProjectiveMatrixSetoid v 2) (G (i o)*g (r (q o)))=
      Quotient.mk (localProjectiveMatrixSetoid v 2) (g o) := by
    apply Quotient.sound
    refine ⟨z o,hz o,U o,hU o,?_⟩
    rw [hsg o,hsi o]
    dsimp [g₀]
    rw [Matrix.smul_mul,Matrix.mul_assoc]
  have hhcos (o : O) : Quotient.mk (localProjectiveMatrixSetoid v 4) (H (i o)*h (r (q o)))=
      Quotient.mk (localProjectiveMatrixSetoid v 4) (h o) := by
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
    · change Quotient.mk (localProjectiveMatrixSetoid v 2) (g o)=
        Quotient.mk (localProjectiveMatrixSetoid v 2) (g o')
      rw [←hgcos o,←hgcos o',hq',hi']
    · change Quotient.mk (localProjectiveMatrixSetoid v 4) (h o)=
        Quotient.mk (localProjectiveMatrixSetoid v 4) (h o')
      rw [←hhcos o,←hhcos o',hq',hi']
  exact (Fintype.card_le_of_injective code hi).trans (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ hcard)

end SelmerRank


namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def smoothAdmissibleQuadricCosets (a : Fin 20→LocalIntegers v) :
    Set (LocalProjectiveMatrixCoset v 2×LocalProjectiveMatrixCoset v 4) :=
  {p | ∃ (g : Matrix (Fin 2) (Fin 2) (LocalField v))
      (h : Matrix (Fin 4) (Fin 4) (LocalField v)) (b : Fin 20→LocalIntegers v),
    g.det*h.det=1 ∧ quadricVectorTransform ((LocalIntegers v).subtype ∘ a) g h=
      (LocalIntegers v).subtype ∘ b ∧
    quadricDeltaStarData.eval (IsLocalRing.residue (LocalIntegers v) ∘ b)=0 ∧
    ¬quadricDeltaStarData.singular (IsLocalRing.residue (LocalIntegers v) ∘ b) ∧
    (Quotient.mk (localProjectiveMatrixSetoid v 2) g,
      Quotient.mk (localProjectiveMatrixSetoid v 4) h)=p}

theorem smoothAdmissibleQuadricCosets_subset (a : Fin 20→LocalIntegers v) :
    smoothAdmissibleQuadricCosets v a⊆admissibleQuadricCosets v a := by
  rintro p ⟨g,h,b,hd,he,_,_,hp⟩
  refine ⟨g,h,hd,?_,hp⟩
  intro i
  change localValuation v (quadricVectorTransform ((LocalIntegers v).subtype ∘ a) g h i)≤1
  rw [congrFun he i]
  exact (b i).property

/-- Actual smooth admissible projective cosets have a uniform count,
given a bounded projective stabilizer list and the previously used
finite diagonal stabilizer input. -/
theorem smoothAdmissibleQuadricCosets_card (hs : QuadricFiniteDiagonalStabilizerInput) :
    ∃ C N : ℕ,∀ (w : FinitePrime K),
      (24:LocalResidue w)≠0 → (331776:LocalResidue w)≠0 → (191102976:LocalResidue w)≠0 →
      N<Nat.card (LocalResidue w) →
      ∀ (a : Fin 20→LocalIntegers w),
      integralPolynomialValue w (quadricDiscriminantPolynomial ℤ) a≠0 →
      ∀ {S : Type} [Fintype S]
      (G : S→Matrix (Fin 2) (Fin 2) (LocalField w))
      (H : S→Matrix (Fin 4) (Fin 4) (LocalField w)),
      (∀ s t,s.det*t.det=1→quadricVectorTransform ((LocalIntegers w).subtype ∘ a) s t=
        (LocalIntegers w).subtype ∘ a→∃ i : S,∃ z z' : LocalField w,
          z≠0 ∧ z'≠0 ∧ s=z • G i ∧ t=z' • H i) →
      Finite (smoothAdmissibleQuadricCosets w a) ∧
      Nat.card (smoothAdmissibleQuadricCosets w a)≤C*Fintype.card S := by
  obtain ⟨C,N,hCN⟩ := quadric_smoothCosetFamily_count (K:=K)
  obtain ⟨_,_,hfin⟩ := admissibleQuadricCosets_card (K:=K) hs
  refine ⟨C,N,?_⟩
  intro w hu hA hB hq a ha S _ G H hstab
  let O := smoothAdmissibleQuadricCosets w a
  let : Finite (admissibleQuadricCosets w a) := (hfin w a ha).1
  let : Finite O := Finite.of_injective
    (fun p : O=>(⟨p.val,smoothAdmissibleQuadricCosets_subset w a p.property⟩ :
      admissibleQuadricCosets w a)) (fun _ _ h=>Subtype.ext (congrArg (fun p : admissibleQuadricCosets w a=>p.val) h))
  let : Fintype O := Fintype.ofFinite _
  choose g h b hd he hz hreg hp using fun p : O=>p.property
  have hinj : Function.Injective (fun p=>(Quotient.mk (localProjectiveMatrixSetoid w 2) (g p),
      Quotient.mk (localProjectiveMatrixSetoid w 4) (h p))) := by
    intro p p' heq
    change (Quotient.mk (localProjectiveMatrixSetoid w 2) (g p),
      Quotient.mk (localProjectiveMatrixSetoid w 4) (h p)) =
      (Quotient.mk (localProjectiveMatrixSetoid w 2) (g p'),
      Quotient.mk (localProjectiveMatrixSetoid w 4) (h p')) at heq
    rw [hp p,hp p'] at heq
    exact Subtype.ext heq
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hCN w hu hA hB hq a g h b G H hd he (fun p=>⟨hz p,hreg p⟩) hinj hstab

end SelmerRank
