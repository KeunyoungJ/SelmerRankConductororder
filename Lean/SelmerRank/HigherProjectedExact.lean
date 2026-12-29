import SelmerRank.HigherTwistedCandidate
import SelmerRank.HigherHaarMain

/-! The signed and correction sums count a single finite family of
twisted lattice points with nonnegative weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField MeasureTheory
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherWeilLattice HomogeneousDiscriminant CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K)) (c : ℕ)
    (t : Data (n+1) K) (T : Finset (GlobalTwistedVectors (twist t)))

theorem aggregate_counts (J : Finset (NonzeroIntegralIdeal K))
    (Z : NonzeroIntegralIdeal K → Type) (hZ : ∀ I, Finite (Z I))
    (r : ∀ I, Z I → Residues S I c (n+1))
    (A : ∀ I, Z I → Set (Index (n+1) K → ℝ)) (a : ∀ I, Z I → ℝ)
    (hT : ∀ x I z, embedding x.val ∈ A I z → x ∈ T) :
    (∑ I ∈ J, ∑ᶠ z, a I z * projectedCount S c t I (r I z) (A I z)) =
    ∑ x ∈ T, ∑ I ∈ J, ∑ᶠ z,
      if labelResidue S I c (globalRecord t x) = r I z ∧ embedding x.val ∈ A I z then a I z else 0 := by
  rw [Finset.sum_comm (s:=T)]
  refine Finset.sum_congr rfl fun I _ => ?_
  let := hZ I
  let : Fintype (Z I) := Fintype.ofFinite _
  simp_rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm (s:=T)]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold projectedCount
  rw [projected_count_eq t S I c _ _ T (fun x => hT x I z),Finset.mul_sum]
  simp


theorem band_sum_eq (Y : ℝ) (a : ∀ I : NonzeroIntegralIdeal K, Residues S I c (n+1) → ℝ) :
    bandCount D S c Y a = ∑ I ∈ idealNormInterval (K:=K) Y (Y^2),
      ∑ᶠ r, ((3:ℝ)^(idealPrimeSupport I \ S).card * bandIndicator D S I c r) * a I r := by
  refine Finset.sum_congr rfl fun I _ => ?_
  split
  · let : Finite (Residues S I c (n+1)) := twistedResidueTuple_finite (places S I) (orders S I c) _
    let : Fintype (Residues S I c (n+1)) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
    simp [mul_assoc]
  · rename_i hn
    have h (r : Residues S I c (n+1)) : bandIndicator D S I c r = 0 :=
      ite_eq_right fun ⟨x,hx,_⟩ => hn ⟨x,hx⟩
    simp [h]

def windowWeight (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (Y : ℝ) (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ)) (x : GlobalTwistedVectors (twist t)) :=
  if embedding x.val ∈ B then
    upper D S Y (labelWeight S w (fun y J =>
      if embedding x.val ∈ A (labels D c y (S ∪ J)) then 1 else 0)) (globalRecord t x)
  else 0


theorem projected_exact (hc : 0 < c)
    (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ (U : Finset (FinitePrime K)) (x y : AdelicVectors K (n+1)) (v : FinitePrime K),
      v ∈ S ∪ idealPrimeSupport (D.selectedIdeal S x U) → D.eval (x v) ≠ 0 →
      localVectorCongruent v (x v) (y v) (recordPrecisionOrder S (D.selectedIdeal S x U) c v) →
      w v (x v) = w v (y v))
    (Y : ℝ) (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ)) (hA : ∀ l, A l ⊆ B)
    (hT : ∀ x, embedding x.val ∈ B → x ∈ T)
    (hr : ∀ x, embedding x.val ∈ B → RegularVector D (globalRecord t x)) :
    projectedTotal D S c w Y (projectedRegion D S c A) B (projectedCount S c t) =
      ∑ x ∈ T, windowWeight D S c t w Y A B x := by
  unfold projectedTotal signedCount
  rw [band_sum_eq]
  rw [aggregate_counts S c t T _ (fun I => Cylinders S I c (n+1)) (fun I => finite S I c (n+1))
    (fun _ z => z.2) (projectedRegion D S c A) (fun I => coefficient D S I c w)
    (fun x _ _ hx => hT x (hA _ hx))]
  rw [aggregate_counts S c t T _ (fun I => Residues S I c (n+1)) (fun I => twistedResidueTuple_finite (places S I) (orders S I c) _)
    (fun _ z => z) (fun _ _ => B) (fun I r => 3^(idealPrimeSupport I \ S).card * bandIndicator D S I c r)
    (fun x _ _ hx => hT x hx)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : embedding x.val ∈ B
  · rw [windowWeight,ite_eq_left hx,weighted_expansion D S c hc w hw (fun l => if embedding x.val ∈ A l then 1 else 0) _ (hr x hx)]
    congr 1
    · refine Finset.sum_congr rfl fun I _ => finsum_congr fun z => ?_
      by_cases hz : labelResidue S I c (globalRecord t x) = z.2 <;> simp [projectedRegion,hz]
    · refine Finset.sum_congr rfl fun I _ => ?_
      let : Finite (Residues S I c (n+1)) := twistedResidueTuple_finite (places S I) (orders S I c) _
      let : Fintype (Residues S I c (n+1)) := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Finset.mul_sum]
      simp [hx]
  · have h (l) : embedding x.val ∉ A l := fun h => hx (hA _ h)
    simp [windowWeight,hx,projectedRegion,h]


theorem window_nonneg (w : ∀ v : FinitePrime K, (Fin (n+1) → LocalIntegers v) → ℝ)
    (hw : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (Y : ℝ) (hY : 0 < Y) (A : Labels K (n+1) c → Set (Index (n+1) K → ℝ))
    (B : Set (Index (n+1) K → ℝ)) (x : GlobalTwistedVectors (twist t))
    (hr : embedding x.val ∈ B → RegularVector D (globalRecord t x)) :
    0 ≤ windowWeight D S c t w Y A B x := by
  unfold windowWeight
  split
  · rename_i hx
    exact upper_label D S c Y hY w hw (fun l => if embedding x.val ∈ A l then 1 else 0)
      (fun _ => by split <;> simp) _ (hr hx)
  · exact le_rfl

end SelmerRank.HigherRecord
