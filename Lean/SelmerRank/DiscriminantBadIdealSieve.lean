import SelmerRank.DiscriminantBadIdeal
import SelmerRank.DiscriminantSmallIdealSieve

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {K : Type} [Field K] [NumberField K]

def largeBadIdealBox (B L : ℝ) : Set (Fin (n+1)→𝓞 K) :=
  {x | (∀ i,x i∈integralArchBox B) ∧ D.eval x≠0 ∧ L<((D.badIdeal x).val.absNorm:ℝ)}

theorem largeBadIdealBox_cover (B L : ℝ) (hB : 0≤B) (hL : 1≤L)
    (hE : ∀ v∈D.exceptionalPlaces K,primeNorm v≤L) :
    D.largeBadIdealBox (K:=K) B L⊆D.largePrimeSingularBox B L∪(D.smallIdealBadBox (K:=K) B L hB : Set (Fin (n+1)→𝓞 K)) := by
  intro x hx
  have hb : ∀ i,x i∈integralArchBox B := hx.1
  have hd : D.eval x≠0 := hx.2.1
  by_cases hsmall : ∀ v∈idealPrimeSupport (D.badIdeal x),primeNorm v≤L
  · obtain ⟨J,hJI,hJ,hJ'⟩ := integralIdeal_divisor_cutoff (D.badIdeal x) L hL hx.2.2 hsmall
    have hJn : J≠0 := by
      intro hz
      rw [Ideal.absNorm_eq_zero_iff.mpr hz,Nat.cast_zero] at hJ
      linarith
    let I : NonzeroIntegralIdeal K := ⟨J,hJn⟩
    right
    apply (D.mem_smallIdealBadBox B L hB x).mpr
    refine ⟨I,hJ,hJ',?_⟩
    apply (D.mem_integralBadBox I B hB x).mpr
    exact ⟨hb,fun v hv=>D.badIdeal_divisor_mem_badRegion x hd I hJI v hv⟩
  · push Not at hsmall
    obtain ⟨v,hv,hvL⟩ := hsmall
    have hE' : v∉D.exceptionalPlaces K := fun he=>(not_le_of_gt hvL) (hE v he)
    have hpos : 0<D.badOrder x v := by
      rw [← D.badIdeal_multiplicity]
      exact Nat.pos_of_ne_zero ((mem_idealPrimeSupport _ _).mp hv)
    left
    exact ⟨hb,v,hE',hvL,(D.badOrder_pos x v hpos).resolve_left hE'⟩

/-- Both large-bad-ideal point errors over the number-field coefficient
box; the first two terms come from one large singular prime, the third
from a divisor between L and L². -/
theorem largeBadIdealBox_bound (hn : 0<n) (he : 0<e) (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ,0<C ∧ ∀ B L : ℝ,2≤B→B^δ≤L→L^2≤B^(Module.finrank ℚ K)→
      (∀ v∈D.exceptionalPlaces K,primeNorm v≤L)→
      ((D.largeBadIdealBox (K:=K) B L).ncard:ℝ)≤
        C*(B^(Module.finrank ℚ K*(n+1))/L+B^(Module.finrank ℚ K*n)+
          B^(Module.finrank ℚ K*(n+1))/L^(1/(4*e):ℝ)) := by
  obtain ⟨C₁,hC₁,h₁⟩ := D.largePrimeSingularBox_power_bound (K:=K) hn he δ hδ
  obtain ⟨C₂,hC₂,h₂⟩ := D.smallIdealBadBox_bound (K:=K) hn he
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro B L hB hL hBL hE
  have hb : 0≤B := by linarith
  have hl₁ : 1≤L := (Real.one_le_rpow (by linarith : 1≤B) hδ.le).trans hL
  have hsub := D.largeBadIdealBox_cover (K:=K) B L hb hl₁ hE
  have hu : (D.largePrimeSingularBox (K:=K) B L∪(D.smallIdealBadBox (K:=K) B L hb : Set (Fin (n+1)→𝓞 K))).Finite :=
    (D.largePrimeSingularBox_finite B L hb).union (D.smallIdealBadBox (K:=K) B L hb).finite_toSet
  have hcard := Set.ncard_le_ncard hsub hu
  have hunion := Set.ncard_union_le (s:=D.largePrimeSingularBox (K:=K) B L)
    (t:=(D.smallIdealBadBox (K:=K) B L hb : Set (Fin (n+1)→𝓞 K)))
  rw [Set.ncard_coe_finset] at hunion
  have hcard' : ((D.largeBadIdealBox (K:=K) B L).ncard:ℝ)≤
      ((D.largePrimeSingularBox (K:=K) B L).ncard:ℝ)+(D.smallIdealBadBox (K:=K) B L hb).card := by
    exact_mod_cast hcard.trans hunion
  have hL₀ : 0<L := zero_lt_one.trans_le hl₁
  refine hcard'.trans ((add_le_add (h₁ B L hB hL) (h₂ B L hb hL₀ hBL)).trans ?_)
  let x := B^(Module.finrank ℚ K*(n+1))/L
  let y := B^(Module.finrank ℚ K*n)
  let z := B^(Module.finrank ℚ K*(n+1))/L^(1/(4*e):ℝ)
  rw [mul_div_assoc]
  change C₁*(x+y)+C₂*z≤(C₁+C₂)*(x+y+z)
  have hx : 0≤x := by dsimp [x]; positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hz : 0≤z := by dsimp [z]; positivity
  nlinarith [mul_nonneg hC₁.le hz,mul_nonneg hC₂.le hx,mul_nonneg hC₂.le hy]

end SelmerRank.HomogeneousDiscriminant
