import SelmerRank.DiscriminantInvariantPair
import SelmerRank.ActualConductor
import SelmerRank.PairLocalData

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem globalInteger_coeffOrder_nonneg (v : FinitePrime K) (a : 𝓞 K) :
    0≤coeffOrder v (algebraMap (𝓞 K) K a) := by
  by_cases h : a=0
  · simp [h,coeffOrder]
  · apply (globalInteger_mem_primePower_iff v a h 0).mp
    simp

theorem globalInteger_coeffOrder_zero_of_residue (v : FinitePrime K) (a : 𝓞 K)
    (ha : HomogeneousDiscriminant.residueMap v a≠0) :
    coeffOrder v (algebraMap (𝓞 K) K a)=0 := by
  have hne : a≠0 := by intro hz; exact ha (by rw [hz,map_zero])
  have h₀ := globalInteger_coeffOrder_nonneg v a
  have h₁ : ¬ (1:ℤ)≤coeffOrder v (algebraMap (𝓞 K) K a) := by
    intro hh
    have hm := (globalInteger_mem_primePower_iff v a hne 1).mpr hh
    rw [pow_one] at hm
    exact ha ((HomogeneousDiscriminant.residueMap_eq_zero v a).mpr hm)
  omega

namespace IntegralInvariantDiscriminant
variable {n e : ℕ} {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)

def pairOfVector (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) : Pair K :=
  ⟨(I.evalA (fun i=>algebraMap (𝓞 K) K (x i)),I.evalB (fun i=>algebraMap (𝓞 K) K (x i))),by
    intro hz
    have hne : algebraMap (𝓞 K) K (D.eval x)≠0 := (map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective _ _)).mpr hx
    apply hne
    change (algebraMap (𝓞 K) K) (MvPolynomial.eval x (D.poly (𝓞 K)))=0
    rw [D.eval_map]
    change D.eval (fun i=>algebraMap (𝓞 K) K (x i))=0
    rw [I.eval_formula,hz,mul_zero]⟩

omit [NumberField K] in
theorem pairOfVector_A (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    (I.pairOfVector x hx).val.1=algebraMap (𝓞 K) K (I.evalA x) := (I.evalA_map _ x).symm

omit [NumberField K] in
theorem pairOfVector_B (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    (I.pairOfVector x hx).val.2=algebraMap (𝓞 K) K (I.evalB x) := (I.evalB_map _ x).symm

omit [NumberField K] in
theorem pairOfVector_discriminant (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) :
    (shortCurve (I.pairOfVector x hx)).Δ=algebraMap (𝓞 K) K (D.eval x) := by
  rw [shortCurve_discriminant]
  change _=(algebraMap (𝓞 K) K) (MvPolynomial.eval x (D.poly (𝓞 K)))
  rw [D.eval_map]
  change _=D.eval (fun i=>algebraMap (𝓞 K) K (x i))
  exact (I.eval_formula _).symm

theorem pairOfVector_content_nonneg (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K) :
    0≤contentOrder v (I.pairOfVector x hx) := by
  have ha := globalInteger_coeffOrder_nonneg v (I.evalA x)
  have hb := globalInteger_coeffOrder_nonneg v (I.evalB x)
  unfold contentOrder weightedOrder
  rw [I.pairOfVector_A,I.pairOfVector_B]
  split <;> (try split) <;> omega

theorem pairOfVector_discOrder (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K) :
    coeffOrder v (algebraMap (𝓞 K) K (D.eval x))=
      12*contentOrder v (I.pairOfVector x hx)+primitiveDisc v (pairClass (I.pairOfVector x hx)) := by
  rw [← I.pairOfVector_discriminant x hx]
  change coeffOrder v ((shortCurve (I.pairOfVector x hx)).Δ':K)=_
  rw [coeffOrder_unit]
  change _=12*contentOrder v (I.pairOfVector x hx)+
    (ordPrime K v (shortCurve (I.pairOfVector x hx)).Δ'-12*contentOrder v (I.pairOfVector x hx))
  ring

theorem singular_of_positive_content (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K)
    (hc : 0<contentOrder v (I.pairOfVector x hx)) :
    D.singular (fun i=>HomogeneousDiscriminant.residueMap v (x i)) := by
  let p := I.pairOfVector x hx
  have hA : HomogeneousDiscriminant.residueMap v (I.evalA x)=0 := by
    by_cases hz : I.evalA x=0
    · rw [hz,map_zero]
    · apply (HomogeneousDiscriminant.residueMap_eq_zero v _).mpr
      have he : p.val.1≠0 := by rw [I.pairOfVector_A]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hz
      have hc' : 0<contentOrder v p := hc
      unfold contentOrder weightedOrder at hc'
      rw [ite_eq_right he] at hc'
      have hh : 1≤coeffOrder v p.val.1 := by split at hc' <;> omega
      rw [I.pairOfVector_A] at hh
      simpa only [pow_one] using (globalInteger_mem_primePower_iff v (I.evalA x) hz 1).mpr hh
  have hB : HomogeneousDiscriminant.residueMap v (I.evalB x)=0 := by
    by_cases hz : I.evalB x=0
    · rw [hz,map_zero]
    · apply (HomogeneousDiscriminant.residueMap_eq_zero v _).mpr
      have he : p.val.2≠0 := by rw [I.pairOfVector_B]; exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hz
      have hc' : 0<contentOrder v p := hc
      unfold contentOrder weightedOrder at hc'
      split at hc'
      · have hh : 1≤coeffOrder v p.val.2 := by omega
        rw [I.pairOfVector_B] at hh
        simpa only [pow_one] using (globalInteger_mem_primePower_iff v (I.evalB x) hz 1).mpr hh
      · have hh : 1≤coeffOrder v p.val.2 := by omega
        rw [I.pairOfVector_B] at hh
        simpa only [pow_one] using (globalInteger_mem_primePower_iff v (I.evalB x) hz 1).mpr hh
  apply I.singular_of_zero_invariants
  · rw [← I.evalA_map]; exact hA
  · rw [← I.evalB_map]; exact hB

/-- Primewise content divisibility in the actual discriminant bad ideal,
including either zero invariant coordinate. -/
theorem contentOrder_le_badOrder (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0) (v : FinitePrime K) :
    12*contentOrder v (I.pairOfVector x hx)≤(D.badOrder x v:ℤ) := by
  have hdisc := I.pairOfVector_discOrder x hx v
  have hc := I.pairOfVector_content_nonneg x hx v
  have hp := primitiveDisc_nonneg v (pairClass (I.pairOfVector x hx))
  by_cases h : 0<contentOrder v (I.pairOfVector x hx)
  · rw [HomogeneousDiscriminant.badOrder,ite_eq_left (Or.inr (I.singular_of_positive_content x hx v h))]
    omega
  · omega

end IntegralInvariantDiscriminant
end SelmerRank
