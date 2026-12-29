import SelmerRank.RationalTwoTorsion
import SelmerRank.HeightCalibration

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Set Module
open scoped NumberField Classical Topology nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawCubicRootSample (a : IntegralContent K) (Z : ℝ) : Finset (Pair K) :=
  (rawPairs a Z).filter fun p => ∃ x : K, x^3+p.val.1*x+p.val.2=0

theorem rawPair_coeff_integral_ideal (a : IntegralContent K) (Z : ℝ) (p : Pair K) (hp : p ∈ rawPairs a Z) :
    p.val.1 ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) ∧
      p.val.2 ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) := by
  obtain ⟨hA,hB⟩ := (pair_integral_iff_content p a).mpr ((mem_rawPairs a Z p).mp hp).2.2.2.1
  rw [Ideal.one_eq_top,FractionalIdeal.coeIdeal_top]
  exact ⟨FractionalIdeal.coeIdeal_le_one hA,FractionalIdeal.coeIdeal_le_one hB⟩

theorem rawCubicRootSample_bound (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 0 < Z → ((rawCubicRootSample a Z).card:ℝ) ≤ C*Z^(1/2:ℝ) := by
  obtain ⟨R,hR,hbox⟩ := archShell_anisotropic_box (K:=K)
  let n := Module.finrank ℚ K
  have hn : 0 < (n:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have ha := zero_lt_one.trans_le (excessNorm_one_le a)
  let C₀ := max 1 R
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  refine ⟨(3*C₀^2)^n*(6*C₀)^n*(excessNorm a)^6,by positivity,fun Z hZ => ?_⟩
  let W := Z*(excessNorm a)^12
  have hW : 0 < W := by dsimp [W]; positivity
  let Q := C₀*W^(1/(6*(n:ℝ)))
  have hQ : 0 < Q := mul_pos (by linarith) (Real.rpow_pos_of_pos hW _)
  let T := rawCubicRootSample a Z
  have hroot : ∀ p ∈ T, ∃ x : K, x^3+p.val.1*x+p.val.2=0 := fun p hp => (Finset.mem_filter.mp hp).2
  let root (p : Pair K) : K := if hp : p ∈ T then (hroot p hp).choose else 0
  have hroot' p (hp : p ∈ T) : (root p)^3+p.val.1*(root p)+p.val.2=0 := by
    dsimp [root]
    rw [dite_eq_left hp]
    exact (hroot p hp).choose_spec
  have hb (p : Pair K) (hp : p ∈ T) :
      p.val.1 ≠ 0 ∧ root p ≠ 0 ∧
      ‖mixedEmbedding K p.val.1‖ ≤ Q^2 ∧ ‖mixedEmbedding K (root p)‖ ≤ 2*Q := by
    obtain ⟨h₁,h₂,hr,hc,hH⟩ := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp hp).1
    have hs : archPairOf p ∈ archShell W univ := by
      refine ⟨⟨archRegular_pair p h₁ h₂,(archUnitRegion_pair p).mpr hr⟩,?_,mem_univ _⟩
      rw [archPairHeight_pair]
      exact (div_lt_iff₀ (pow_pos ha 12)).mp hH
    have hAB := hbox W hW _ hs
    have hQ₂ : R*W^(1/(3*(n:ℝ))) ≤ Q^2 := by
      unfold Q
      rw [mul_pow,← Real.rpow_mul_natCast hW.le]
      have he : (1/(6*(n:ℝ)))*2=1/(3*(n:ℝ)) := by field_simp; ring
      simp only [Nat.cast_ofNat,he]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by nlinarith)) (by positivity)
    have hQ₃ : R*W^(1/(2*(n:ℝ))) ≤ Q^3 := by
      unfold Q
      rw [mul_pow,← Real.rpow_mul_natCast hW.le]
      have he : (1/(6*(n:ℝ)))*3=1/(2*(n:ℝ)) := by field_simp; ring
      simp only [Nat.cast_ofNat,he]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by nlinarith [mul_nonneg (show 0 ≤ C₀^2 by positivity) (show 0 ≤ C₀-1 by linarith)])) (by positivity)
    have hA := hAB.1.trans hQ₂
    have hB := hAB.2.trans hQ₃
    refine ⟨h₁,fun hz => h₂ ?_,hA,cubicRoot_arch_bound _ _ _ Q hQ.le hA hB (hroot' p hp)⟩
    simpa [hz] using hroot' p hp
  have hInt (p : Pair K) (hp : p ∈ T) :
      p.val.1 ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) ∧ root p ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) := by
    obtain ⟨hA,hB⟩ := rawPair_coeff_integral_ideal a Z p (Finset.mem_filter.mp hp).1
    obtain ⟨A,_,hA'⟩ := (FractionalIdeal.mem_coeIdeal _).mp hA
    obtain ⟨B,_,hB'⟩ := (FractionalIdeal.mem_coeIdeal _).mp hB
    exact ⟨hA,cubicRoot_integral A B (root p) (by rw [hA',hB']; exact hroot' p hp)⟩
  let U := T.image (fun p => p.val.1)
  let V := T.image root
  have hU : (U.card:ℝ) ≤ (3*Q^2)^n := by
    have hh := idealIntegral_packing (1:IntegralContent K) U (Q^2) (by positivity) (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hb p hp).1,(hInt p hp).1,(hb p hp).2.2.1⟩)
    simpa [excessNorm] using hh
  have hV : (V.card:ℝ) ≤ (6*Q)^n := by
    have hh := idealIntegral_packing (1:IntegralContent K) V (2*Q) (by positivity) (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hb p hp).2.1,(hInt p hp).2,(hb p hp).2.2.2⟩)
    simpa [excessNorm,← mul_assoc,show (3:ℝ)*2=6 by norm_num] using hh
  have hc : T.card ≤ U.card*V.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => (p.val.1,root p))
    · exact fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
    · intro p hp q hq he
      change (p.val.1,root p) = (q.val.1,root q) at he
      have hA : p.val.1 = q.val.1 := (Prod.mk.inj he).1
      have hx : root p = root q := (Prod.mk.inj he).2
      apply Subtype.ext
      refine Prod.ext hA ?_
      have h1 := hroot' p hp
      have h2 := hroot' q hq
      rw [hA,hx] at h1
      linear_combination h1-h2
  calc
    (T.card:ℝ) ≤ U.card*V.card := by exact_mod_cast hc
    _ ≤ (3*Q^2)^n*(6*Q)^n := mul_le_mul hU hV (by positivity) (by positivity)
    _ = _ := by
      have he₁ : (3*Q^2)^n = (3*C₀^2)^n*W^(1/3:ℝ) := by
        unfold Q
        rw [mul_pow (a := C₀),← Real.rpow_mul_natCast hW.le,← mul_assoc,mul_pow,← Real.rpow_mul_natCast hW.le]
        push_cast
        congr 2
        field_simp
        ring
      have he₂ : (6*Q)^n = (6*C₀)^n*W^(1/6:ℝ) := by
        unfold Q
        rw [← mul_assoc,mul_pow,← Real.rpow_mul_natCast hW.le]
        congr 2
        field_simp
      rw [he₁,he₂,show (3*C₀^2)^n*W^(1/3:ℝ)*((6*C₀)^n*W^(1/6:ℝ)) =
        (3*C₀^2)^n*(6*C₀)^n*(W^(1/3:ℝ)*W^(1/6:ℝ)) by ring,
        ← Real.rpow_add hW,show (1/3:ℝ)+1/6=1/2 by norm_num]
      unfold W
      rw [Real.mul_rpow hZ.le (by positivity),← Real.rpow_natCast_mul ha.le,
        show ((12:ℕ):ℝ)*(1/2)=6 by norm_num,Real.rpow_ofNat]
      ring

end SelmerRank
