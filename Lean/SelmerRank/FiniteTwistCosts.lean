import SelmerRank.RootRatio

set_option autoImplicit false
noncomputable section
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def WildExponents.uniformBound (W : WildExponents K) (v : FinitePrime K) : ℕ :=
  if v ∈ wildPlaces K then W.bound v else 2

theorem WildExponents.exponent_le_uniformBound (W : WildExponents K) (E : IsoClass K)
    (v : FinitePrime K) : W.exponent E v ≤ W.uniformBound v := by
  by_cases hv : v ∈ wildPlaces K
  · simpa [WildExponents.exponent,WildExponents.uniformBound,hv,(mem_wildPlaces v).mp hv] using W.le_bound E v hv
  · have h6 : (6 : 𝓞 K) ∉ v.asIdeal := fun h => hv ((mem_wildPlaces v).mpr h)
    simp only [WildExponents.uniformBound,hv,ite_false,WildExponents.exponent,h6,tameFormula]
    split <;> (try split) <;> omega

/-- For a fixed finite set of local primes, every vector of exponents
belongs to the indicated product of finite initial segments. -/
def WildExponents.exponentVector (W : WildExponents K) (S : Finset (FinitePrime K))
    (E : IsoClass K) : (v : S) → Fin (W.uniformBound v + 1) :=
  fun v => ⟨W.exponent E v, Nat.lt_succ_of_le (W.exponent_le_uniformBound E v)⟩

theorem WildExponents.cost_range_finite (W : WildExponents K) (d : Kˣ)
    (S : Finset (FinitePrime K)) :
    (Set.range (fun E => ∏ v ∈ S, W.localRatio E d v)).Finite := by
  let f := fun (a b : (v : S) → Fin (W.uniformBound v + 1)) =>
    ∏ v : S, primeNorm v.val ^ ((b v : ℤ) - (a v : ℤ))
  have he : ∀ E, (∏ v ∈ S, W.localRatio E d v) =
      f (W.exponentVector S E) (W.exponentVector S (twist (squareClass d) E)) := by
    intro E
    simp only [f,WildExponents.exponentVector,WildExponents.localRatio,Fin.val_mk]
    rw [← Finset.prod_attach]
    simp
  apply (Set.finite_range (fun ab : ((v : S) → Fin (W.uniformBound v + 1)) ×
    ((v : S) → Fin (W.uniformBound v + 1)) => f ab.1 ab.2)).subset
  rintro x ⟨E,rfl⟩
  exact ⟨⟨W.exponentVector S E,W.exponentVector S (twist (squareClass d) E)⟩,(he E).symm⟩

theorem actualTwistCost_finite (hC : LocalConductorInput K) (H : HilbertInput K) (d : Kˣ) :
    (Set.range (fun E => actualTwistCost (hC := hC) H E d)).Finite :=
  (actualConductorData hC).cost_range_finite d (ramifiedPlaces H d)

theorem actualTwistCost_pos (hC : LocalConductorInput K) (H : HilbertInput K)
    (E : IsoClass K) (d : Kˣ) :
    0 < actualTwistCost (hC := hC) H E d := by
  apply Finset.prod_pos
  intro v _
  exact zpow_pos (zero_lt_one.trans_le (primeNorm_one_le v)) _

theorem twist_bound_iff {hC : LocalConductorInput K} (R : LocalRootNumberInput hC)
    (H : HilbertInput K) (E : IsoClass K) (d : Kˣ) {X : ℝ} (hX : 0 < X) :
    ((actualConductorData hC).candidateNorm (twist (squareClass d) E) : ℝ) < X ↔
      ((actualConductorData hC).candidateNorm E : ℝ) / X * actualTwistCost (hC := hC) H E d < 1 := by
  rw [actualTwistCost_identity R H E d,div_mul_eq_mul_div,div_lt_one hX]

end SelmerRank
