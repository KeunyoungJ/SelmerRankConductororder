import SelmerRank.HigherDiagonalSupport

/-! Integral equations for the full boundary and their pullback
to the generic fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open Conductor.Diagonal Conductor.Diagonal.Graph
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ}

def integralDiagonal (n : ℕ) : Set (integralScheme n) :=
  (integralEmbedding n) ⁻¹' ProjectiveSpectrum.zeroLocus _
    (Set.range (fun z : Fin n × Fin n × Index n × Index n =>
      diagonalQuad ℤ z.1 z.2.1 z.2.2.1 z.2.2.2))

theorem integral_diagonal_closed (n : ℕ) : IsClosed (integralDiagonal n) :=
  (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage (integralEmbedding n).continuous

theorem integral_diagonal_mem (x : integralScheme n) :
    x ∈ integralDiagonal n ↔ ∀ a b k l, diagonalQuad ℤ a b k l ∈
      (integralEmbedding n x).asHomogeneousIdeal := by
  change Set.range (fun z : Fin n × Fin n × Index n × Index n =>
    diagonalQuad ℤ z.1 z.2.1 z.2.2.1 z.2.2.2) ⊆
      ((integralEmbedding n x).asHomogeneousIdeal : Set (MvPolynomial (Index n) ℤ)) ↔ _
  rw [Set.range_subset_iff]
  exact ⟨fun h a b k l => h (a,b,k,l),fun h z => h _ _ _ _⟩

theorem generic_diagonal (x : scheme n) :
    genericEmbedding n x ∈ integralDiagonal n ↔ (show Model n from x) ∈ diagonalSupport n := by
  rw [integral_diagonal_mem,diagonal_mem]
  have h : integralEmbedding n (genericEmbedding n x) = ambientGeneric n (embedding n x) :=
    congrArg (fun f : scheme n ⟶ integralAmbient n => f x) (genericEmbedding_ambient n)
  rw [h]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun k => forall_congr' fun l => ?_
  change MvPolynomial.map (Int.castRingHom ℚ) (diagonalQuad ℤ a b k l) ∈
    (embedding n x).asHomogeneousIdeal ↔ _
  simp only [diagonalQuad,diagonalTest,map_mul,map_sub,MvPolynomial.map_X]
  rfl

def integralFull (n : ℕ) : Set (integralScheme n) := integralBoundary n ∪ integralDiagonal n

theorem integral_full_closed (n : ℕ) : IsClosed (integralFull n) :=
  (integralBoundary_closed n).union (integral_diagonal_closed n)

theorem generic_full_support (n : ℕ) :
    closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) ⊆ integralFull n := by
  apply closure_minimal _ (integral_full_closed n)
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with h | h
  · exact Or.inl (show x ∈ genericEmbedding n ⁻¹' integralBoundary n from
      (genericEmbedding_boundary n).symm ▸ h)
  · exact Or.inr ((generic_diagonal x).mpr h)


variable {K : Type} [Field K] [NumberField K]

theorem local_diagonal_quad (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (a b : Fin n) (k l : Index n) :
    let z := localGraphCoordinates v x hx
    let p := IsLocalRing.closedPoint (PrimeValuationRing v)
    diagonalQuad ℤ a b k l ∈
      (integralEmbedding n (localGraphSection v x hx p)).asHomogeneousIdeal ↔
      v.valuation K (diagonalTest (fun u => (z u : K)) a b k l) < 1 := by
  let p := IsLocalRing.closedPoint (PrimeValuationRing v)
  have he := congrArg (fun f : fieldBase (PrimeValuationRing v) ⟶ integralAmbient n => f p)
    (localGraphSection_ambient v x hx)
  change (integralEmbedding n) (localGraphSection v x hx p) = localGraphAmbientSection v x hx p at he
  dsimp only
  rw [he]
  refine (integralProjectiveMap_mem (localGraphCoordinates v x hx) (localGraphPivot v x hx)
    (localGraphCoordinates_pivot v x hx) p (diagonal_homogeneous a b k l)).trans ?_
  change _ ∈ IsLocalRing.maximalIdeal (PrimeValuationRing v) ↔ _
  rw [(v.valuation K).mem_maximalIdeal_iff]
  simp only [diagonalQuad,diagonalTest,map_mul,map_sub,eval₂Hom_X']
  rfl


theorem local_slice (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (a : Fin n) :
    let p := localGraphPivot v x hx
    let z := fun u => (localGraphCoordinates v x hx u : K)
    z (slice p a true) = x a * z (slice p a false) ∧
      (if p.1 a then x a else 1) * z (slice p a false) = 1 := by
  let p := localGraphPivot v x hx
  let z := fun u => (localGraphCoordinates v x hx u : K)
  have he := (localGraphCoordinates_normalized v x hx).2
  change z = (affine x p)⁻¹ • affine x at he
  have hs : z (slice p a (p.1 a)) = 1 := by
    rw [show slice p a (p.1 a) = p by simp [slice,Function.update_eq_self]]
    simp [z,p,localGraphCoordinates_pivot]
  have ha : z (slice p a true) = x a * z (slice p a false) := by
    rw [he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    change _ * segre x (fun _ => 1) (directions x) _ = _ * (_ * segre x (fun _ => 1) (directions x) _)
    rw [slice_segre,slice_segre]
    simp
    ring
  refine ⟨ha,?_⟩
  change (if p.1 a then x a else 1) * z (slice p a false) = 1
  cases h : p.1 a <;> rw [h] at hs
  · simpa only [Bool.false_eq_true,↓reduceIte,one_mul] using hs
  · rw [ite_eq_left rfl,← ha]; exact hs


theorem local_diagonal_contact (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (hr : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (h : localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      integralDiagonal n) :
    (∃ i, v ∈ markedRadicalSupport (x i)) ∨ ∀ i j, v.valuation K (x i-x j) < 1 := by
  by_cases hm : ∃ i, v ∈ markedRadicalSupport (x i)
  · exact Or.inl hm
  let p := localGraphPivot v x hx
  let z := fun u => (localGraphCoordinates v x hx u : K)
  have hb (i : Fin n) : v.valuation K (z (slice p i false)) = 1 := by
    have hi := (local_slice v x hx i).2
    change (if p.1 i then x i else 1) * z (slice p i false) = 1 at hi
    have hu : v.valuation K (x i) = 1 := by
      have hn : v ∉ coeffSupport (x i) := fun he =>
        hm ⟨i,Finset.mem_union_left _ he⟩
      exact not_not.mp (mt (valuation_ne_one_iff_order_ne_zero v (hr i).1).mp
        (mt (mem_coeffSupport _ _).mpr hn))
    have hh := congrArg (v.valuation K) hi
    rw [map_mul,map_one] at hh
    cases hpi : p.1 i <;> simp [hpi,hu] at hh <;> exact hh
  refine Or.inr fun i j => ?_
  have ht := (local_diagonal_quad v x hx i j p p).mp ((integral_diagonal_mem _).mp h i j p p)
  change v.valuation K (diagonalTest z i j p p) < 1 at ht
  have ha (i : Fin n) : z (slice p i true) = x i * z (slice p i false) :=
    (local_slice v x hx i).1
  rw [diagonalTest,ha,ha,show x i * z (slice p i false) * z (slice p j false) -
    z (slice p i false) * (x j * z (slice p j false)) = (x i-x j) * z (slice p i false) *
      z (slice p j false) by ring,map_mul,map_mul,hb,hb,mul_one,mul_one] at ht
  exact ht


theorem full_contact (v : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (hr : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (h : localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
      closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n))) :
    (∃ i, v ∈ markedRadicalSupport (x i)) ∨ ∀ i j, v.valuation K (x i-x j) < 1 := by
  rcases generic_full_support n h with hm | hd
  · exact Or.inl ((localGraphSection_contact v x hx hr).mp
      (by rw [integralBoundary_range]; exact hm))
  · exact local_diagonal_contact v x hx hr hd

theorem full_contact_finite (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (hr : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hd : ∃ i j, x i ≠ x j) :
    {v : FinitePrime K | v ≠ v₀ ∧
      localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
        closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n))}.Finite := by
  obtain ⟨i,j,hij⟩ := hd
  let R := (Finset.univ : Finset (Fin n)).biUnion (fun a => markedRadicalSupport (x a))
  apply (R ∪ coeffSupport (x i-x j)).finite_toSet.subset
  intro v hv
  apply Finset.mem_union.mpr
  rcases full_contact v x hx hr hv.2 with ⟨a,ha⟩ | h
  · exact Or.inl (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ha⟩)
  · exact Or.inr ((mem_coeffSupport _ _).mpr
      ((valuation_ne_one_iff_order_ne_zero v (sub_ne_zero.mpr hij)).mp (h i j).ne))


def fullCount (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0) : ℝ :=
  ∑ᶠ v : FinitePrime K, if v ≠ v₀ ∧
      localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
        closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n))
    then Real.log (primeNorm v) else 0

theorem full_count_bound [NeZero n] (v₀ : FinitePrime K) (x : Fin n → K) (hx : affine x ≠ 0)
    (hr : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (hd : ∃ i j, x i ≠ x j) :
    fullCount v₀ x hx ≤
      (∑ i, Real.log (markedRadical (x i))) + graphExceptionalHeight x -
        Real.log (localExceptionalFactor (FinitePlace.mk v₀).val x) +
        (Module.finrank ℚ K:ℝ)*Real.log 4 := by
  let T := (full_contact_finite v₀ x hx hr hd).toFinset
  have ht (v : FinitePrime K) : v ∈ T ↔ v ≠ v₀ ∧
      localGraphSection v x hx (IsLocalRing.closedPoint (PrimeValuationRing v)) ∈
        closure (genericEmbedding n '' (show Set (scheme n) from fullSupport n)) :=
    Set.Finite.mem_toFinset _
  unfold fullCount
  rw [finsum_eq_sum_of_support_subset _ (s := T) (fun v hv =>
    (ht v).mpr (Classical.byContradiction fun h => hv (ite_eq_right h)))]
  refine (Finset.sum_le_sum fun v hv => ?_).trans
    (diagonal_count_bound x hr hd v₀ T (fun hv => ((ht _).mp hv).1 rfl)
      (fun v hv => full_contact v x hx hr ((ht v).mp hv).2))
  rw [ite_eq_left ((ht _).mp hv)]

end SelmerRank.HigherRecord
