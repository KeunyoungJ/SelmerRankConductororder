import SelmerRank.QuarticGlobalOrbitFibers

set_option autoImplicit false
noncomputable section
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Uniform fixed-rational-orbit bound for the actual binary quartics
of a prescribed bad record, using projective integrality at every
finite place and the smooth-arrival restriction at the other places. -/
theorem quarticGlobalOrbit_record_bound (ε : ℝ) (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (f : BinaryQuartic K) (_hd : f.discInvariant≠0)
      (S B : Finset (FinitePrime K))
      (hf : ∀ v, (f.map (algebraMap K (LocalField v))).IsLocalIntegral v)
      (_hs : ∀ v∉S, quarticLocalDiscOrder f v (hf v)=0)
      (_htame : ∀ v∈S\B, (6:𝓞 K)∉v.asIdeal)
      (L Z : ℝ), (∏ v∈S∩B, primeNorm v^(quarticLocalDiscOrder f v (hf v)))≤L →
      primeSetNorm S≤Z →
      Finite (QuarticIntegralOrbitQuotient f S B) ∧
      (Nat.card (QuarticIntegralOrbitQuotient f S B):ℝ)≤C*L^5*Z^ε := by
  obtain ⟨C,hC,h⟩ := quarticCosetsForRecord_product_bound (K:=K) ε he
  refine ⟨C,hC,?_⟩
  intro f hd S B hf hs htame L Z hL hZ
  obtain ⟨hfin,hcard⟩ := quarticGlobalOrbit_count_le f hd S B hf hs htame
  exact ⟨hfin,(by exact_mod_cast hcard : (Nat.card (QuarticIntegralOrbitQuotient f S B):ℝ)≤
    Nat.card (∀ v : S, quarticCosetsForRecord f B v.val)).trans (h f hd S B hf htame L Z hL hZ).2⟩

end SelmerRank
