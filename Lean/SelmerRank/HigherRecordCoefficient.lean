import SelmerRank.HigherSelectedLabel
import SelmerRank.QuarticBodyExpansion

/-! Signed coefficients and band indicators on the finite residue
partition. The signed terms are only evaluated at selected witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))
    (I : NonzeroIntegralIdeal K) (c : ℕ)

def RegularVector (x : AdelicVectors K (n+1)) : Prop :=
  (∀ v, D.eval (x v) ≠ 0) ∧ {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite

def witness (r : Residues S I c (n+1)) (x : AdelicVectors K (n+1)) : Prop :=
  RegularVector D x ∧ selected D S I x ∧ labelResidue S I c x = r

def lift (r : Residues S I c (n+1)) : AdelicVectors K (n+1) :=
  if h : ∃ x, witness D S I c r x then h.choose else 0

theorem lift_spec (r : Residues S I c (n+1)) (h : ∃ x, witness D S I c r x) :
    witness D S I c r (lift D S I c r) := by
  rw [lift,dite_eq_left h]
  exact h.choose_spec

def coefficient (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (z : Cylinders S I c (n+1)) : ℝ :=
  if (∃ x, witness D S I c z.2 x) ∧ z.1.val ⊆ idealPrimeSupport I \ S then
    (-1:ℝ)^((idealPrimeSupport I \ S) \ z.1.val).card *
      localProduct S w (lift D S I c z.2) z.1.val
  else 0

theorem coefficient_abs (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) (z : Cylinders S I c (n+1)) :
    |coefficient D S I c w z| ≤ 1 := by
  unfold coefficient
  split
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (product_range S w hw _ _).1]
    exact (product_range S w hw _ _).2
  · simp

def bandIndicator (r : Residues S I c (n+1)) :=
  if ∃ x ∈ D.recordEvent S I, labelResidue S I c x = r then (1:ℝ) else 0

theorem bandIndicator_eq (hc : 0 < c) (x : AdelicVectors K (n+1)) :
    bandIndicator D S I c (labelResidue S I c x) =
      (D.recordEvent S I).indicator (fun _ => (1:ℝ)) x := by
  rw [bandIndicator,Set.indicator]
  by_cases hx : x ∈ D.recordEvent S I
  · rw [ite_eq_left hx,ite_eq_left ⟨x,hx,rfl⟩]
  · rw [ite_eq_right hx,ite_eq_right]
    rintro ⟨y,hy,he⟩
    exact hx (record_event_transfer D S I c hc y x ((agrees_iff S I c y x).mpr he) hy)


theorem coefficient_eq (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x)
    (J : RecordSubset I) :
    coefficient D S I c w (J,labelResidue S I c x) =
      if selected D S I x ∧ J.val ⊆ idealPrimeSupport I \ S then
        (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card * localProduct S w x J.val else 0 := by
  let r := labelResidue S I c x
  by_cases hs : selected D S I x ∧ J.val ⊆ idealPrimeSupport I \ S
  · have h : ∃ y, witness D S I c r y := ⟨x,hx,hs.1,rfl⟩
    have he := (lift_spec D S I c r h).2.2
    have ha := (agrees_iff S I c _ _).mpr he.symm
    have hw' (v : FinitePrime K) (hv : v ∈ places S I)
        (he' : localVectorCongruent v (x v) (lift D S I c r v) (recordPrecisionOrder S I c v)) :
        w v (x v) = w v (lift D S I c r v) := by
      apply hw (idealPrimeSupport I \ S) x _ v _ (hx.1 v)
      · rw [hs.1.2]
        exact he'
      · rw [hs.1.2]
        exact hv
    rw [ite_eq_left hs,coefficient,ite_eq_left ⟨h,hs.2⟩]
    exact congrArg (fun z => (-1:ℝ)^((idealPrimeSupport I \ S) \ J.val).card * z)
      (product_transfer S I c x _ ha w hw' J.val hs.2).symm
  · rw [ite_eq_right hs,coefficient,ite_eq_right]
    rintro ⟨⟨y,hy,hsel,hr⟩,hj⟩
    exact hs ⟨selected_transfer D S I c hc y x hy.1 hy.2 hx.2
      ((agrees_iff S I c _ _).mpr hr) hsel,hj⟩


def signedTerm (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (z : Cylinders S I c (n+1)) : ℝ :=
  if labelResidue S I c x = z.2 then coefficient D S I c w z * ψ x z.1.val else 0

theorem signed_sum (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x) :
    (∑ᶠ z, signedTerm D S I c w ψ x z) =
      if selected D S I x then recordDifference (labelWeight S w ψ x) (idealPrimeSupport I \ S) else 0 := by
  let : Finite (RecordSubset I) := Finite.of_equiv _ (recordSubsetEquiv I).symm
  let : Finite (Residues S I c (n+1)) := twistedResidueTuple_finite (places S I) (orders S I c) _
  refine (QuarticPoint.quarticBodySum_prod (signedTerm D S I c w ψ x)
    (labelResidue S I c x) (fun z hz => ite_eq_right hz)).trans ?_
  apply QuarticPoint.quarticBodySum_subsets S I
  intro J
  rw [signedTerm,ite_eq_left rfl,coefficient_eq D S I c hc w hw x hx J]
  split <;> simp [labelWeight,mul_assoc]


theorem band_sum (hc : 0 < c) (x : AdelicVectors K (n+1)) :
    (∑ᶠ r : Residues S I c (n+1), if labelResidue S I c x = r then bandIndicator D S I c r else 0) =
      (D.recordEvent S I).indicator (fun _ => (1:ℝ)) x := by
  rw [finsum_eq_single _ (labelResidue S I c x) (fun _ h => ite_eq_right h.symm),
    ite_eq_left rfl,bandIndicator_eq D S I c hc x]

theorem upper_expansion (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (T : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x T) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x T) c v) →
      w v (x v) = w v (y v))
    (ψ : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ)
    (x : AdelicVectors K (n+1)) (hx : RegularVector D x) (Y : ℝ) :
    upper D S Y (labelWeight S w ψ) x =
      (∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset, ∑ᶠ z, signedTerm D S I c w ψ x z) +
        ∑ I ∈ idealNormInterval (K:=K) Y (Y^2), (3:ℝ)^(idealPrimeSupport I \ S).card *
          ∑ᶠ r : Residues S I c (n+1), if labelResidue S I c x = r then bandIndicator D S I c r else 0 := by
  rw [upper,indices D S Y x hx.1 hx.2,bandCost]
  congr 1
  · exact Finset.sum_congr rfl (fun I _ => (signed_sum D S I c hc w hw ψ x hx).symm)
  · apply Finset.sum_congr rfl
    intro I _
    rw [band_sum D S I c hc]
    by_cases h : x ∈ D.recordEvent S I <;> simp [h]

end SelmerRank.HigherRecord
