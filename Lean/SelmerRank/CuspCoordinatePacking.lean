import SelmerRank.CuspTorusTruncation
import SelmerRank.ArchIdealPacking

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical BigOperators NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

theorem integralCoordinate_norm_ge_one (I : IntegralContent K) (x : K)
    (hx : x ∈ (I.val:NFFractionalIdeal K)) (hx₀ : x≠0) :
    1≤‖mixedEmbedding K x‖ :=
  (Real.one_le_rpow (excessNorm_one_le I) (by positivity)).trans (idealIntegral_norm_lower I x hx hx₀)

/-- A finite sample of integral coordinates, permitting zero, has
at most one plus the volume-order packing bound. -/
theorem integralCoordinate_card_bound (I : IntegralContent K) (S : Finset K) (R : ℝ) (hR : 0≤R)
    (hS : ∀ x ∈ S, x ∈ (I.val:NFFractionalIdeal K) ∧ ‖mixedEmbedding K x‖≤R) :
    (S.card:ℝ)≤1+(3*R)^(Module.finrank ℚ K) := by
  let T := S.erase 0
  have ht : ∀ x ∈ T, x≠0 ∧ x ∈ (I.val:NFFractionalIdeal K) ∧ ‖mixedEmbedding K x‖≤R := by
    intro x hx
    exact ⟨(Finset.mem_erase.mp hx).1,hS x (Finset.mem_erase.mp hx).2⟩
  have h := idealIntegral_packing I T R hR ht
  have h' := h.trans (div_le_self (by positivity) (excessNorm_one_le I))
  have hsub : S ⊆ insert 0 T := by
    intro x hx
    by_cases he : x=0
    · simp [he]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hx⟩)
  have hc : S.card≤T.card+1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 T)
  exact (by exact_mod_cast hc : (S.card:ℝ)≤(T.card:ℝ)+1).trans (by linarith)

theorem integralCoordinate_small_zero (I : IntegralContent K) (x : K)
    (hx : x ∈ (I.val:NFFractionalIdeal K)) (hn : ‖mixedEmbedding K x‖<1) :
    x=0 := by
  by_contra he
  exact not_le_of_gt hn (integralCoordinate_norm_ge_one I x hx he)

def cuspCoordinateConstant (K : Type) [Field K] [NumberField K] (c : ℝ) : ℝ :=
  (1+(3:ℝ)^(Module.finrank ℚ K))*Real.exp (-c)

theorem cuspCoordinateConstant_one_le (c : ℝ) (hc : c≤0) :
    1≤cuspCoordinateConstant K c := by
  unfold cuspCoordinateConstant
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (Real.one_le_exp (neg_nonneg.mpr hc))

variable {ι : Type} [Fintype ι] (S : Finset (ι → K)) (I : ι → IntegralContent K) (a : ι → Kˣ)

def cuspCoordinateImage (i : ι) : Finset K :=
  S.image (fun x => (a i:K)*x i)

omit [NumberField K] in
theorem cuspCoordinateImage_card_product :
    S.card≤∏ i, (cuspCoordinateImage S a i).card := by
  let f : ↥S → (∀ i, ↥(cuspCoordinateImage S a i)) :=
    fun x i => ⟨(a i:K)*x.val i,Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ (a i).ne_zero (congrArg Subtype.val (congrFun he i))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_pi] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- Uniform product bound for genuine lattice tuples. Each coordinate
has a fixed nonzero denominator-clearing factor. The forced zero
coordinates contribute one, while every other one contributes a
constant times its full n-dimensional volume. -/
theorem cuspCoordinatePacking_bound (w : ι → ℝ) (c : ℝ) (hc : c≤0)
    (hS : ∀ x ∈ S, ∀ i, (a i:K)*x i ∈ ((I i).val:NFFractionalIdeal K) ∧
      ‖mixedEmbedding K ((a i:K)*x i)‖≤Real.exp ((w i-c)/(Module.finrank ℚ K:ℝ))) :
    (S.card:ℝ) ≤ (cuspCoordinateConstant K c)^(Fintype.card ι) *
      Real.exp (∑ i ∈ Finset.univ.filter (fun i => c≤w i), w i) := by
  let n := Module.finrank ℚ K
  have hn : (0:ℝ)<n := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  let C := cuspCoordinateConstant K c
  have hC : 1≤C := cuspCoordinateConstant_one_le c hc
  have hchoice (i : ι) : ((cuspCoordinateImage S a i).card:ℝ)≤
      if c≤w i then C*Real.exp (w i) else 1 := by
    let R := Real.exp ((w i-c)/(n:ℝ))
    have hR : 0<R := Real.exp_pos _
    have hT : ∀ x ∈ cuspCoordinateImage S a i,
        x ∈ ((I i).val:NFFractionalIdeal K) ∧ ‖mixedEmbedding K x‖≤R := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact hS y hy i
    split
    · rename_i hw
      have hR₁ : 1≤R := Real.one_le_exp (div_nonneg (sub_nonneg.mpr hw) hn.le)
      have h := integralCoordinate_card_bound (I i) (cuspCoordinateImage S a i) R hR.le hT
      have hp : 1≤R^n := one_le_pow₀ hR₁
      have he : R^n=Real.exp (w i-c) := by
        dsimp [R]
        rw [← Real.rpow_natCast,← Real.exp_mul,div_mul_cancel₀ _ hn.ne']
      calc
        _ ≤ 1+(3*R)^n := h
        _ ≤ (1+(3:ℝ)^n)*R^n := by rw [mul_pow,add_mul,one_mul]; linarith
        _ = C*Real.exp (w i) := by rw [he,sub_eq_add_neg,Real.exp_add]; dsimp [C,cuspCoordinateConstant,n]; ring
    · rename_i hw
      have hR₁ : R<1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hw)) hn)
      have hsub : cuspCoordinateImage S a i ⊆ {0} := by
        intro x hx
        exact Finset.mem_singleton.mpr (integralCoordinate_small_zero (I i) x (hT x hx).1 ((hT x hx).2.trans_lt hR₁))
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
  have hcard : (S.card:ℝ)≤∏ i, ((cuspCoordinateImage S a i).card:ℝ) := by
    exact_mod_cast cuspCoordinateImage_card_product S a
  refine hcard.trans ((Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hchoice i)).trans ?_)
  have he : ∏ i, (if c≤w i then C*Real.exp (w i) else (1:ℝ)) =
      ∏ i ∈ Finset.univ.filter (fun i => c≤w i), C*Real.exp (w i) := by rw [Finset.prod_filter]
  rw [he,Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact pow_le_pow_right₀ hC ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

end SelmerRank
