import SelmerRank.RamifiedQuadraticField
import SelmerRank.ValuationExtension

/-! Coordinates over the odd quadratic extension. The two summands in
the quadratic basis have distinct valuations when both are nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Polynomial
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (d : Kˣ)
    (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
local notation "F₀" => LocalField v
local notation "L" => OddQuadraticField v d hodd
local notation "i" => algebraMap F₀ L
local notation "D" => algebraMap K F₀ (d:K)
local notation "r" => AdjoinRoot.root (localQuadraticPolynomial v d)
local instance oddLocalChar (w : FinitePrime K) : CharZero (LocalField w) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem odd_root_square : (r:L)^2 = i D := by
  have he := AdjoinRoot.eval₂_root (localQuadraticPolynomial v d)
  rw [localQuadraticPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,sub_eq_zero] at he
  exact he

theorem odd_conjugation (σ : L ≃ₐ[F₀] L) (hσ : σ ≠ 1) :
    σ (r:L) = -r ∧ ∀ x : L, σ (σ x) = x := by
  have e := congrArg σ (odd_root_square v d hodd)
  rw [map_pow,σ.commutes,←odd_root_square v d hodd] at e
  have h : σ (r:L) = -r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hr|hr
    · exact (hσ (AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext hr))).elim
    · exact hr
  refine ⟨h,?_⟩
  have he : (σ.toAlgHom.comp σ.toAlgHom) = AlgHom.id F₀ L :=
    AdjoinRoot.algHom_ext (by simp [h])
  exact fun x => DFunLike.congr_fun he x

theorem odd_coordinate_split (σ : L ≃ₐ[F₀] L) (hσ : σ ≠ 1) (x : L) :
    ∃ a b : F₀, x = i a + i b * r ∧ σ x = i a - i b * r := by
  obtain ⟨hr,h⟩ := odd_conjugation v d hodd σ hσ
  let : CharZero L := charZero_of_injective_algebraMap (i).injective
  have hd : (r:L) ≠ 0 := fun he => (map_ne_zero_iff _ (i).injective |>.mpr
    ((map_ne_zero_iff _ (algebraMap K F₀).injective).mpr d.ne_zero)) (by rw [←odd_root_square v d hodd,he]; simp)
  have fix (y : L) (hy : σ y = y) : y ∈ Set.range i := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=LocalField v) y).mpr
    intro τ
    by_cases hτ : τ = 1
    · rw [hτ]; rfl
    have he : τ = σ := AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext
      ((odd_conjugation v d hodd τ hτ).1.trans hr.symm))
    rw [he,hy]
  obtain ⟨a,ha⟩ := fix ((x+σ x)/2) (by rw [map_div₀,map_add,h,map_ofNat,add_comm])
  obtain ⟨b,hb⟩ := fix ((x-σ x)/(2*r)) (by
    rw [map_div₀,map_sub,h,map_mul,map_ofNat,hr,←neg_sub, mul_neg, neg_div_neg_eq])
  refine ⟨a,b,?_,?_⟩ <;> rw [ha,hb] <;> field_simp <;> ring

theorem odd_weight_distinct (B : ValuationSubring L) (hB : B.comap i = LocalIntegers v)
    (a b : F₀) (ha : a ≠ 0) (hb : b ≠ 0) :
    B.valuation (i a) ≠ B.valuation (i b * r) := by
  intro e
  have ht : B.valuation (i (a^2)) = B.valuation (i (b^2*D)) := by
    rw [map_pow,map_mul,map_pow,map_pow,←odd_root_square v d hodd,←mul_pow,map_pow,e]
  have hc : localValuation v (a^2) = localValuation v (b^2*D) := by
    have h (s t : F₀) : B.valuation (i s) ≤ B.valuation (i t) ↔
        localValuation v s ≤ localValuation v t := by
      by_cases ht₀ : t = 0
      · simp [ht₀]
      rw [←div_le_one₀ ((B.valuation).pos_iff.mpr ((map_ne_zero_iff _ (i).injective).mpr ht₀)),
        ←map_div₀,←map_div₀,B.valuation_le_one_iff,←ValuationSubring.mem_comap,hB]
      change localValuation v (s/t) ≤ 1 ↔ _
      rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr ht₀)]
    exact le_antisymm ((h _ _).mp ht.le) ((h _ _).mp ht.ge)
  rw [map_pow,map_mul,map_pow,localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,
    ←WithZero.exp_log ((localValuation v).ne_zero_iff.mpr ha),
    ←WithZero.exp_log ((localValuation v).ne_zero_iff.mpr hb),←WithZero.exp_nsmul,
    ←WithZero.exp_nsmul,←WithZero.exp_add,WithZero.exp_injective.eq_iff] at hc
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hc
  exact hodd ⟨(localValuation v b).log - (localValuation v a).log,by omega⟩

theorem odd_integral_coordinates (B : ValuationSubring L) (hB : B.comap i = LocalIntegers v)
    (a b : F₀) (h : i a + i b * r ∈ B) :
    a ∈ LocalIntegers v ∧ B.valuation (i b * r) < 1 := by
  have hb₀ : B.valuation (i b * r) ≠ 1 := by
    by_cases hb : b = 0
    · simp [hb]
    simpa using (odd_weight_distinct v d hodd B hB 1 b one_ne_zero hb).symm
  have h₁ : B.valuation (i a) ≤ 1 ∧ B.valuation (i b * r) ≤ 1 := by
    have e := (B.valuation_le_one_iff _).mpr h
    by_cases ha : a = 0
    · simp [ha] at e ⊢
      exact e
    by_cases hb : b = 0
    · simp [hb] at e ⊢
      exact e
    rw [B.valuation.map_add_of_distinct_val (odd_weight_distinct v d hodd B hB a b ha hb),
      max_le_iff] at e
    exact e
  exact ⟨hB ▸ (show a ∈ B.comap i from (B.valuation_le_one_iff _).mp h₁.1),
    lt_of_le_of_ne h₁.2 hb₀⟩

theorem odd_residue_coordinates (B : ValuationSubring L) (hB : B.comap i = LocalIntegers v)
    (σ : L ≃ₐ[F₀] L) (hσ : σ ≠ 1) (x : L) (hx : x ∈ B) :
    ∃ a : LocalIntegers v, ∃ ha : i a ∈ B, ∃ hσx : σ x ∈ B,
      IsLocalRing.residue B ⟨x,hx⟩ = IsLocalRing.residue B ⟨i a,ha⟩ ∧
      IsLocalRing.residue B ⟨σ x,hσx⟩ = IsLocalRing.residue B ⟨i a,ha⟩ := by
  obtain ⟨a,b,he,he'⟩ := odd_coordinate_split v d hodd σ hσ x
  obtain ⟨ha,hb⟩ := odd_integral_coordinates v d hodd B hB a b (he ▸ hx)
  have hm : i a ∈ B := show a ∈ B.comap i from hB.symm ▸ ha
  have hn := (B.valuation_le_one_iff _).mp hb.le
  let z : B := ⟨i b*r,hn⟩
  have hz : IsLocalRing.residue B z = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((B.valuation_lt_one_iff z).mpr hb)
  refine ⟨⟨a,ha⟩,hm,he' ▸ sub_mem hm hn,?_,?_⟩
  · rw [show (⟨x,hx⟩:B)=⟨i a,hm⟩+z from Subtype.ext he,map_add,hz,add_zero]
  · rw [show (⟨σ x,_⟩:B)=⟨i a,hm⟩-z from Subtype.ext he',map_sub,hz,sub_zero]

end SelmerRank.HigherRecord
