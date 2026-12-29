import SelmerRank.LocalGraphSection

set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory
open scoped NumberField Classical

namespace SelmerRank

open Conductor.Diagonal Conductor.Diagonal.Graph

variable {K : Type} [Field K] [NumberField K]

/-- The counting test in OAI.NumberTheory.Vojta.Hit with S₀ empty.
The local point is an actual morphism from the valuation subring. -/
def fieldModelHit {X : Scheme.{0}} {π : X ⟶ rationalBase} {D : X.IdealSheafData}
    (M : Vojta.Model π D) (P : fieldBase K ⟶ X) (v : FinitePrime K) : Prop :=
  ∃ s : fieldBase (PrimeValuationRing v) ⟶ M.space,
    localGraphGeneric v ≫ s = P ≫ M.generic ∧
    s (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈ closure (M.generic '' Set.range D.subschemeι)

def fieldModelCount {X : Scheme.{0}} {π : X ⟶ rationalBase} {D : X.IdealSheafData}
    (M : Vojta.Model π D) (P : fieldBase K ⟶ X) : ℝ :=
  ∑ᶠ v : FinitePrime K, if fieldModelHit M P v then Real.log (primeNorm v) else 0

variable {n : ℕ}

theorem graphHit_subset_radical (x : Fin n → K) (hx : affine x ≠ 0)
    (hreg : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (v : FinitePrime K)
    (hh : fieldModelHit (vojtaModel n) (fieldGraphMorphism x hx) v) :
    ∃ i, v ∈ markedRadicalSupport (x i) := by
  obtain ⟨s,hs,hm⟩ := hh
  have hmodel : s ≫ integralToSpec n =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (PrimeValuationRing v))) := by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_int _ _)
  have heq := localGraphSection_unique v x hx s hmodel hs
  have hc : closure (genericEmbedding n '' Set.range (boundaryIdeal n).subschemeι) ⊆ integralBoundary n := by
    apply closure_minimal _ (integralBoundary_closed n)
    rw [Set.image_subset_iff,genericEmbedding_boundary,boundary_range]
    exact Set.Subset.rfl
  apply (localGraphSection_contact v x hx hreg).mp
  rw [← heq,integralBoundary_range]
  exact hc hm

theorem log_radical_eq_sum (u : K) :
    Real.log (markedRadical u) = ∑ v ∈ markedRadicalSupport u, Real.log (primeNorm v) := by
  unfold markedRadical primeSetNorm
  exact Real.log_prod fun v _ => (primeNorm_pos v).ne'

theorem sum_biUnion_nonneg_le {ι κ : Type} (S : Finset ι) (T : ι → Finset κ)
    (f : κ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ S.biUnion T, f k ≤ ∑ i ∈ S, ∑ k ∈ T i, f k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := T a) (s₂ := S.biUnion T) (f := f)
    have hnon := Finset.sum_nonneg (s := T a ∩ S.biUnion T) (fun k _ => hf k)
    linarith

theorem graphHit_finite (x : Fin n → K) (hx : affine x ≠ 0)
    (hreg : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    {v | fieldModelHit (vojtaModel n) (fieldGraphMorphism x hx) v}.Finite := by
  let T := (Finset.univ : Finset (Fin n)).biUnion (fun i => markedRadicalSupport (x i))
  apply T.finite_toSet.subset
  intro v hv
  obtain ⟨i,hi⟩ := graphHit_subset_radical x hx hreg v hv
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem graphCount_le_radical (x : Fin n → K) (hx : affine x ≠ 0)
    (hreg : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    fieldModelCount (vojtaModel n) (fieldGraphMorphism x hx) ≤ ∑ i, Real.log (markedRadical (x i)) := by
  let T := (Finset.univ : Finset (Fin n)).biUnion (fun i => markedRadicalSupport (x i))
  unfold fieldModelCount
  rw [finsum_eq_sum_of_support_subset _ (s := T) (by
    intro v hv
    have hh : fieldModelHit (vojtaModel n) (fieldGraphMorphism x hx) v := by
      by_contra hn
      exact hv (ite_eq_right hn)
    obtain ⟨i,hi⟩ := graphHit_subset_radical x hx hreg v hh
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)]
  calc
    _ ≤ ∑ v ∈ T, Real.log (primeNorm v) := Finset.sum_le_sum (fun v _ => by
      split
      · exact le_rfl
      · exact Real.log_nonneg (primeNorm_one_le v))
    _ ≤ ∑ i, ∑ v ∈ markedRadicalSupport (x i), Real.log (primeNorm v) :=
      sum_biUnion_nonneg_le _ _ _ (fun v => Real.log_nonneg (primeNorm_one_le v))
    _ = _ := by simp_rw [log_radical_eq_sum]

theorem finitePrime_nonempty : Nonempty (FinitePrime K) := by
  let I := Ideal.span {(2:𝓞 K)}
  have hn : I ≠ ⊤ := by
    intro h
    have he := Ideal.absNorm_eq_one_iff.mpr h
    change (Ideal.span {(2:𝓞 K)}).absNorm = 1 at he
    rw [Ideal.absNorm_span_singleton,show (2:𝓞 K) = algebraMap ℤ (𝓞 K) 2 by norm_num,
      Algebra.norm_algebraMap,Int.natAbs_pow,RingOfIntegers.rank] at he
    exact (Nat.one_lt_pow (Module.finrank_pos (R := ℚ) (M := K)).ne' (by decide : 1 < (2:ℤ).natAbs)).ne'
      he
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hn
  have hp : P ≠ ⊥ := by
    intro h
    have hp := hIP (Ideal.subset_span (Set.mem_singleton (2:𝓞 K)))
    rw [h,Ideal.mem_bot] at hp
    exact (by norm_num : (2:𝓞 K) ≠ 0) hp
  exact ⟨⟨P,hP.isPrime,hp⟩⟩

end SelmerRank
