import SelmerRank.DiscriminantGeometricSieve
import SelmerRank.IdealMultiplicityCounts
import SelmerRank.DiscriminantResidueMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Filter
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

theorem residueMap_eq_local (v : FinitePrime K) (a : 𝓞 K) :
    residueMap v a=IsLocalRing.residue (LocalIntegers v) (algebraMap (𝓞 K) (LocalIntegers v) a) := by
  unfold residueMap localResidueFieldEquiv localResidueQuotientEquiv residueQuotientMap
  rfl

/-- The full discriminant valuation is retained at exceptional places
and at places of singular discriminant reduction. -/
def badOrder (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) : ℕ :=
  if v∈D.exceptionalPlaces K ∨ D.singular (fun i=>residueMap v (x i)) then
    (coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat else 0

theorem badOrder_cofinite (x : Fin (n+1)→𝓞 K) :
    ∀ᶠ v in cofinite,D.badOrder x v=0 := by
  filter_upwards [coeffOrder_cofinite (algebraMap (𝓞 K) K (D.eval x))] with v hv
  simp [badOrder,hv]

def badIdeal (x : Fin (n+1)→𝓞 K) : NonzeroIntegralIdeal K :=
  ⟨idealOfOrders (D.badOrder x),idealOfOrders_nonzero _ (D.badOrder_cofinite x)⟩

theorem badIdeal_multiplicity (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) :
    idealPrimeMultiplicity (D.badIdeal x) v=D.badOrder x v :=
  idealPrimeMultiplicity_ofOrders _ (D.badOrder_cofinite x) v

theorem badOrder_pos (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) (h : 0<D.badOrder x v) :
    v∈D.exceptionalPlaces K ∨ D.singular (fun i=>residueMap v (x i)) := by
  by_contra hn
  simp [badOrder,hn] at h

theorem badOrder_le (x : Fin (n+1)→𝓞 K) (v : FinitePrime K) :
    D.badOrder x v≤(coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat := by
  unfold badOrder
  split <;> omega

theorem deepRegion_of_badOrder (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (v : FinitePrime K) (j : ℕ) (hj : 0<j) (hj' : j≤D.badOrder x v) :
    (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))∈D.deepRegion v j := by
  have hh := hj'.trans (D.badOrder_le x v)
  have he : (j:ℤ)≤coeffOrder v (algebraMap (𝓞 K) K (D.eval x)) := by omega
  have hp := (globalInteger_mem_primePower_iff v (D.eval x) hx j).mpr he
  rw [← residueQuotientMap_ker,RingHom.mem_ker,residueQuotientMap,RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem] at hp
  change D.eval (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))∈localResidueIdeal v j
  change MvPolynomial.eval _ (D.poly _)∈_
  rw [← D.eval_map]
  exact hp

theorem badRegion_of_badOrder (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (v : FinitePrime K) (j : ℕ) (hj : 0<j) (hj' : j≤D.badOrder x v) :
    (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))∈D.badRegion v j := by
  unfold badRegion
  split
  · rename_i h
    have hs := (D.badOrder_pos x v (hj.trans_le hj')).resolve_left h.1
    change D.singular (fun i=>IsLocalRing.residue _ (algebraMap (𝓞 K) (LocalIntegers v) (x i)))
    simpa only [residueMap_eq_local] using hs
  · exact D.deepRegion_of_badOrder x hx v j hj hj'

theorem badIdeal_divisor_mem_badRegion (x : Fin (n+1)→𝓞 K) (hx : D.eval x≠0)
    (I : NonzeroIntegralIdeal K) (hI : I.val∣(D.badIdeal x).val)
    (v : FinitePrime K) (hv : v∈idealPrimeSupport I) :
    (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i))∈D.badRegion v (idealPrimeMultiplicity I v) := by
  apply D.badRegion_of_badOrder x hx v
  · exact Nat.pos_of_ne_zero ((mem_idealPrimeSupport I v).mp hv)
  · rw [← D.badIdeal_multiplicity]
    exact idealPrimeMultiplicity_le_of_dvd I (D.badIdeal x) hI v

end SelmerRank.HomogeneousDiscriminant
