import SelmerRank.ActualGeometricMultiplication
import SelmerRank.ShaCorankFactors

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (hMW : MordellWeilInput K)

include hMW in
theorem primary_corank_two_factors_actualMultiplication (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (m : IsoClass K → ℕ) (h : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m)
    (E : IsoClass K) :
    ∃ A B : ℝ, 1 ≤ A ∧ A ≤ B ∧
      selmerSize (selmerPointFamily norm negative) 2 E = 2^(m E)*A ∧
      selmerSize (selmerPointFamily norm negative) 4 E = 4^(m E)*B := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨d,A,hA,hAf,he,⟨e⟩⟩ := h E
  let W := shortCurve E.out
  let : AddGroup.FG W.toAffine.Point := classPoints_fg K hMW E
  let finiteR : ∀ n : ℕ, 0 < n → n ≤ 5 → Finite (killedSubgroup W.toAffine.Point n) := fun n hn hn5 => by
    let : Finite (GeometricTorsion W n) := (actualGeometricMultiplication_small E n hn hn5).2.1
    exact Finite.of_injective (fun x : killedSubgroup W.toAffine.Point n =>
      (⟨rationalPointMap W x.val,by rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩ :
        GeometricTorsion W n)) (fun _ _ hh =>
          Subtype.ext (rationalPointMap_injective W (congrArg Subtype.val hh)))
  let : Finite (killedSubgroup W.toAffine.Point 2) := finiteR 2 (by decide) (by decide)
  let : Finite (killedSubgroup W.toAffine.Point 4) := finiteR 4 (by decide) (by decide)
  let f (n : ℕ) := Nat.card (killedSubgroup W.toAffine.Point n) * Nat.card (killedSubgroup A n)
  have hpos : 0 < f 2 := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hle : f 2 ≤ f 4 := Nat.mul_le_mul (killed_card_mono 2 4 (by decide)) (killed_card_mono 2 4 (by decide))
  refine ⟨f 2,f 4,by exact_mod_cast hpos,by exact_mod_cast hle,?_ ,?_⟩
  · have hc := selmer_card_of_primary W 2 d A e 1 (actualGeometricMultiplication_small E 2 (by decide) (by decide)).1
    change (Nat.card (SelmerClasses W 2):ℝ) = _
    rw [he]
    simp only [pow_one] at hc
    have hh : Nat.card (SelmerClasses W 2) = 2^(classRank K E+d)*f 2 := by
      rw [hc]
      change _ = 2^(Module.finrank ℤ W.toAffine.Point+d) * f 2
      unfold f
      rw [mul_assoc]
    exact_mod_cast hh
  · have hc := selmer_card_of_primary W 2 d A e 2 (actualGeometricMultiplication_small E 4 (by decide) (by decide)).1
    change Nat.card (SelmerClasses W 4) = 4^(Module.finrank ℤ W.toAffine.Point+d)*Nat.card (killedSubgroup W.toAffine.Point 4)*Nat.card (killedSubgroup A 4) at hc
    change (Nat.card (SelmerClasses W 4):ℝ) = _
    rw [he]
    have hh : Nat.card (SelmerClasses W 4) = 4^(classRank K E+d)*f 4 := by
      rw [hc]
      change _ = 4^(Module.finrank ℤ W.toAffine.Point+d) * f 4
      unfold f
      rw [mul_assoc]
    exact_mod_cast hh

include hMW in
theorem primary_corank_five_bound_actualMultiplication (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (m : IsoClass K → ℕ) (h : @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m)
    (E : IsoClass K) : (5:ℝ)^(m E) ≤ selmerSize (selmerPointFamily norm negative) 5 E := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d,A,hA,hAf,he,⟨e⟩⟩ := h E
  let W := shortCurve E.out
  let : AddGroup.FG W.toAffine.Point := classPoints_fg K hMW E
  let : Finite (GeometricTorsion W 5) := (actualGeometricMultiplication_small E 5 (by decide) (by decide)).2.1
  let : Finite (killedSubgroup W.toAffine.Point 5) := Finite.of_injective
    (fun x : killedSubgroup W.toAffine.Point 5 => (⟨rationalPointMap W x.val,by
      rw [← map_nsmul,show 5 • x.val = 0 from x.property,map_zero]⟩ : GeometricTorsion W 5))
    (fun _ _ hh => Subtype.ext (rationalPointMap_injective W (congrArg Subtype.val hh)))
  have hc := selmer_card_of_primary W 5 d A e 1 (actualGeometricMultiplication_small E 5 (by decide) (by decide)).1
  simp only [pow_one] at hc
  change (5:ℝ)^(m E) ≤ (Nat.card (SelmerClasses W 5):ℝ)
  rw [he]
  exact_mod_cast (show 5^(classRank K E+d) ≤ Nat.card (SelmerClasses W 5) by
    rw [hc]
    exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := killedSubgroup W.toAffine.Point 5))).trans
      (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := killedSubgroup A 5))))

end SelmerRank
