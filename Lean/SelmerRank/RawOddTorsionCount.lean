import SelmerRank.OddTorsionIntegral
import SelmerRank.ClassTwoTorsionCount

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Module
open scoped Classical NumberField nonZeroDivisors Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def rawOddRootSample (m : ℕ) (a : IntegralContent K) (Z : ℝ) : Finset (Pair K) :=
  (rawPairs a Z).filter fun p => ∃ x : K, oddTorsionForm m p.val.1 p.val.2 x=0

theorem rawOddRootSample_bound (m : ℕ) (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : ℝ, 1 ≤ Z → ((rawOddRootSample m a Z).card:ℝ) ≤ C*Z^(1/2:ℝ) := by
  obtain ⟨R,hR,hbox⟩ := archShell_anisotropic_box (K:=K)
  obtain ⟨D,hD,hrootBound⟩ := oddTorsionForm_arch_bound (K:=K) m
  let n := Module.finrank ℚ K
  have hn : 0 < (n:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have ha := zero_lt_one.trans_le (excessNorm_one_le a)
  let C₀ := max 1 R
  let d := oddTorsionDenominator m
  have hd : 0 < (d:ℝ) := by exact_mod_cast oddTorsionDenominator_pos m
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (oddTorsionDenominator_pos m)
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  refine ⟨8*(3*C₀^2)^n*(3*d*D*C₀)^n*(excessNorm a)^6,by positivity,fun Z hZ => ?_⟩
  let W := Z*(excessNorm a)^12
  have hW : 0 < W := by dsimp [W]; positivity
  have hW' : 1 ≤ W := one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ (excessNorm_one_le a))
  let Q := C₀*W^(1/(6*(n:ℝ)))
  have hQ : 0 < Q := mul_pos (by linarith) (Real.rpow_pos_of_pos hW _)
  have hQ' : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hC₀ (Real.one_le_rpow hW' (by positivity))
  let T := rawOddRootSample m a Z
  have hroot : ∀ p ∈ T, ∃ x : K, oddTorsionForm m p.val.1 p.val.2 x=0 := fun p hp => (Finset.mem_filter.mp hp).2
  let root (p : Pair K) : K := if hp : p ∈ T then (hroot p hp).choose else 0
  have hroot' p (hp : p ∈ T) : oddTorsionForm m p.val.1 p.val.2 (root p)=0 := by
    dsimp [root]
    rw [dite_eq_left hp]
    exact (hroot p hp).choose_spec
  let v (p : Pair K) : K := (d:K)*root p
  have hb (p : Pair K) (hp : p ∈ T) :
      p.val.1 ≠ 0 ∧ ‖mixedEmbedding K p.val.1‖ ≤ Q^2 ∧ ‖mixedEmbedding K (v p)‖ ≤ d*D*Q := by
    obtain ⟨h₁,h₂,hr,hc,hH⟩ := (mem_rawPairs a Z p).mp (Finset.mem_filter.mp hp).1
    have hs : archPairOf p ∈ archShell W Set.univ := by
      refine ⟨⟨archRegular_pair p h₁ h₂,(archUnitRegion_pair p).mpr hr⟩,?_,Set.mem_univ _⟩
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
    have hrt := hrootBound _ _ _ Q hQ hA hB (hroot' p hp)
    refine ⟨h₁,hA,?_⟩
    rw [norm_eq_sup'_normAtPlace]
    apply Finset.sup'_le
    intro w _
    rw [normAtPlace_apply,← InfinitePlace.norm_embedding_eq]
    have hh : w (root p) ≤ D*Q := by
      rw [← normAtPlace_apply]
      exact (by rw [norm_eq_sup'_normAtPlace]; exact Finset.le_sup' (fun z : InfinitePlace K => normAtPlace z (mixedEmbedding K (root p))) (Finset.mem_univ w) : normAtPlace w (mixedEmbedding K (root p)) ≤ ‖mixedEmbedding K (root p)‖).trans hrt
    rw [← InfinitePlace.norm_embedding_eq] at hh
    unfold v
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hInt (p : Pair K) (hp : p ∈ T) :
      p.val.1 ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) ∧ v p ∈ ((1:Ideal (𝓞 K)):NFFractionalIdeal K) := by
    obtain ⟨hA,hB⟩ := rawPair_coeff_integral_ideal a Z p (Finset.mem_filter.mp hp).1
    obtain ⟨A,_,hA'⟩ := (FractionalIdeal.mem_coeIdeal _).mp hA
    obtain ⟨B,_,hB'⟩ := (FractionalIdeal.mem_coeIdeal _).mp hB
    exact ⟨hA,oddTorsion_scaled_root_integral m A B (root p) (by rw [hA',hB']; exact hroot' p hp)⟩
  let U := T.image (fun p => p.val.1)
  let V := T.image v
  have hU : (U.card:ℝ) ≤ (3*Q^2)^n := by
    have hh := idealIntegral_packing (1:IntegralContent K) U (Q^2) (by positivity) (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hb p hp).1,(hInt p hp).1,(hb p hp).2.1⟩)
    simpa [excessNorm] using hh
  have hV : (V.card:ℝ) ≤ 2*(3*d*D*Q)^n := by
    have hh := idealIntegral_packing (1:IntegralContent K) (V.erase 0) (d*D*Q) (by positivity) (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
      exact ⟨(Finset.mem_erase.mp hx).1,(hInt p hp).2,(hb p hp).2.2⟩)
    have he : ((V.erase 0).card:ℝ) ≤ (3*d*D*Q)^n := by simpa [excessNorm,← mul_assoc] using hh
    have hv : V.card ≤ (V.erase 0).card+1 := by
      have h := Finset.pred_card_le_card_erase (s:=V) (a:=0)
      omega
    have hv' : (V.card:ℝ) ≤ ((V.erase 0).card:ℝ)+1 := by exact_mod_cast hv
    have hp : 1 ≤ (3*d*D*Q)^n := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd') hD) hQ')
    linarith
  let f := fun p : Pair K => (p.val.1,v p)
  have hf (p : Pair K) (hp : p ∈ T) : f p ∈ U.product V :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  have hcard (z : K×K) : (T.filter fun p => f p=z).card ≤ 4 := by
    let S := T.filter fun p => f p=z
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp⟩ := hs
      have hz : z.1 ≠ 0 := by
        rw [← (Finset.mem_filter.mp hp).2]
        exact (hb p (Finset.mem_filter.mp hp).1).1
      let x := root p
      have hdK : (d:K) ≠ 0 := by exact_mod_cast (oddTorsionDenominator_pos m).ne'
      have hx (q : Pair K) (hq : q ∈ S) : q.val.1=z.1 ∧ root q=x := by
        have he := Finset.mem_filter.mp hq |>.2
        have he' := Finset.mem_filter.mp hp |>.2
        refine ⟨(show (f q).1=z.1 from congrArg Prod.fst he),?_⟩
        apply mul_left_cancel₀ hdK
        exact (congrArg Prod.snd he).trans (congrArg Prod.snd he').symm
      have hi : S.card = (S.image (fun q => q.val.2)).card := by
        symm
        apply Finset.card_image_iff.mpr
        intro q hq q' hq' he
        exact Subtype.ext (Prod.ext ((hx q hq).1.trans (hx q' hq').1.symm) he)
      rw [hi]
      apply oddTorsion_B_fiber_le m z.1 x hz
      intro B hB
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hB
      rw [← (hx q hq).1,← (hx q hq).2]
      exact hroot' q (Finset.mem_filter.mp hq).1
    · change S.card ≤ 4
      rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  have hc : T.card ≤ 4*(U.card*V.card) := by
    rw [← Finset.card_product,Finset.card_eq_sum_card_fiberwise hf]
    exact (Finset.sum_le_sum (fun z _ => hcard z)).trans_eq (by simp [mul_comm])
  calc
    (T.card:ℝ) ≤ 4*(U.card*V.card) := by exact_mod_cast hc
    _ ≤ 4*((3*Q^2)^n*(2*(3*d*D*Q)^n)) := mul_le_mul_of_nonneg_left (mul_le_mul hU hV (by positivity) (by positivity)) (by norm_num)
    _ = _ := by
      have he₁ : (3*Q^2)^n = (3*C₀^2)^n*W^(1/3:ℝ) := by
        unfold Q
        rw [mul_pow (a := C₀),← Real.rpow_mul_natCast hW.le,← mul_assoc,mul_pow,← Real.rpow_mul_natCast hW.le]
        push_cast
        congr 2
        field_simp
        ring
      have he₂ : (3*d*D*Q)^n = (3*d*D*C₀)^n*W^(1/6:ℝ) := by
        unfold Q
        rw [← mul_assoc,mul_pow,← Real.rpow_mul_natCast hW.le]
        congr 2
        field_simp
      rw [he₁,he₂,show 4*((3*C₀^2)^n*W^(1/3:ℝ)*(2*((3*d*D*C₀)^n*W^(1/6:ℝ)))) =
        8*(3*C₀^2)^n*(3*d*D*C₀)^n*(W^(1/3:ℝ)*W^(1/6:ℝ)) by ring,
        ← Real.rpow_add hW,show (1/3:ℝ)+1/6=1/2 by norm_num]
      unfold W
      rw [Real.mul_rpow (zero_le_one.trans hZ) (by positivity),← Real.rpow_natCast_mul ha.le,
        show ((12:ℕ):ℝ)*(1/2)=6 by norm_num,Real.rpow_ofNat]
      ring

end SelmerRank
