import SelmerRank.ArchPrimePacking
import SelmerRank.RawPairRegion

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Set Module
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawPrimeDivisible (a : IntegralContent K) (Z : ℝ) (v : FinitePrime K) : Finset (Pair K) :=
  (rawPairs a Z).filter fun p => p.val.1 ∈ (v.asIdeal:NFFractionalIdeal K) ∧
    p.val.2 ∈ (v.asIdeal:NFFractionalIdeal K)

set_option maxHeartbeats 2000000 in
theorem rawPrimeDivisible_bound (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ℝ) (v : FinitePrime K), 0 < Z →
      ((rawPrimeDivisible a Z v).card:ℝ) ≤ C*Z^(5/6:ℝ)/primeNorm v^2 := by
  obtain ⟨R,hR,hbox⟩ := archShell_anisotropic_box (K:=K)
  let n := Module.finrank ℚ K
  have hn : 0 < (n:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have ha := zero_lt_one.trans_le (excessNorm_one_le a)
  refine ⟨(3*R)^(2*n)*(excessNorm a)^10,by positivity,?_⟩
  intro Z v hZ
  let T := rawPrimeDivisible a Z v
  let U := T.image (fun p => p.val.1)
  let V := T.image (fun p => p.val.2)
  let W := Z*(excessNorm a)^12
  let R₁ := R*W^(1/(3*(n:ℝ)))
  let R₂ := R*W^(1/(2*(n:ℝ)))
  have hW : 0 < W := by dsimp [W]; positivity
  have hb (p : Pair K) (hp : p ∈ T) :
      p.val.1 ≠ 0 ∧ p.val.2 ≠ 0 ∧
      ‖mixedEmbedding K p.val.1‖ ≤ R₁ ∧ ‖mixedEmbedding K p.val.2‖ ≤ R₂ := by
    obtain ⟨h₁,h₂,hr,hc,hH⟩ := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp hp).1
    have hs : archPairOf p ∈ archShell W univ := by
      refine ⟨⟨archRegular_pair p h₁ h₂,(archUnitRegion_pair p).mpr hr⟩,?_,mem_univ _⟩
      rw [archPairHeight_pair]
      exact (div_lt_iff₀ (pow_pos ha 12)).mp hH
    exact ⟨h₁,h₂,hbox W hW _ hs⟩
  have hU : (U.card:ℝ) ≤ (3*R₁)^n/primeNorm v := by
    apply primeIntegral_packing v U R₁ (by dsimp [R₁]; positivity)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hb p hp).1,(Finset.mem_filter.mp hp).2.1,(hb p hp).2.2.1⟩
  have hV : (V.card:ℝ) ≤ (3*R₂)^n/primeNorm v := by
    apply primeIntegral_packing v V R₂ (by dsimp [R₂]; positivity)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hb p hp).2.1,(Finset.mem_filter.mp hp).2.2,(hb p hp).2.2.2⟩
  have hc : T.card ≤ U.card*V.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn Subtype.val (fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨p,hp,rfl⟩,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩)
      (fun p _ q _ h => Subtype.ext h)
  calc
    (T.card:ℝ) ≤ U.card*V.card := by exact_mod_cast hc
    _ ≤ ((3*R₁)^n/primeNorm v)*((3*R₂)^n/primeNorm v) :=
      mul_le_mul hU hV (by positivity) (by exact div_nonneg (pow_nonneg (by dsimp [R₁]; positivity) _) (primeNorm_pos v).le)
    _ = _ := by
      have he₁ : (3*R₁)^n = (3*R)^n*W^(1/3:ℝ) := by
        dsimp [R₁]
        rw [← mul_assoc,mul_pow,← Real.rpow_mul_natCast hW.le,
          show (1/(3*(n:ℝ)))*(n:ℝ) = 1/3 by field_simp]
      have he₂ : (3*R₂)^n = (3*R)^n*W^(1/2:ℝ) := by
        dsimp [R₂]
        rw [← mul_assoc,mul_pow,← Real.rpow_mul_natCast hW.le,
          show (1/(2*(n:ℝ)))*(n:ℝ) = 1/2 by field_simp]
      rw [he₁,he₂,← mul_div_mul_comm]
      rw [show (3*R)^n*W^(1/3:ℝ)*((3*R)^n*W^(1/2:ℝ)) =
        ((3*R)^n*(3*R)^n)*(W^(1/3:ℝ)*W^(1/2:ℝ)) by ring,
        ← pow_add,show n+n=2*n by omega,← Real.rpow_add hW,show (1/3:ℝ)+1/2=5/6 by norm_num]
      dsimp [W]
      rw [Real.mul_rpow hZ.le (pow_nonneg ha.le _),← Real.rpow_natCast_mul ha.le,
        show ((12:ℕ):ℝ)*(5/6)=10 by norm_num,Real.rpow_ofNat]
      ring


theorem rawPrimeDivisible_union_bound (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ℝ) (S : Finset (FinitePrime K)), 0 < Z →
      (((S.biUnion fun v => rawPrimeDivisible a Z v).card:ℕ):ℝ) ≤
        C*Z^(5/6:ℝ)*∑ v ∈ S, 1/primeNorm v^2 := by
  obtain ⟨C,hC,h⟩ := rawPrimeDivisible_bound a
  refine ⟨C,hC,?_⟩
  intro Z S hZ
  calc
    _ ≤ ∑ v ∈ S, ((rawPrimeDivisible a Z v).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ v ∈ S, C*Z^(5/6:ℝ)/primeNorm v^2 := Finset.sum_le_sum fun v _ => h Z v hZ
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring

end SelmerRank
