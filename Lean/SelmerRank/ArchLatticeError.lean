import SelmerRank.ArchLatticeFamily
import SelmerRank.CoordinateSeparation

set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Set Module
open scoped NumberField Classical Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def latticeSaving (K : Type) [Field K] [NumberField K] : ℝ :=
  1/(3*(Module.finrank ℚ K:ℝ))

theorem latticeSaving_pos : 0 < latticeSaving K := by
  unfold latticeSaving
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  positivity

theorem latticeSaving_le : latticeSaving K ≤ 1/3 := by
  unfold latticeSaving
  have hn : 1 ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Module.finrank_pos (R:=ℚ) (M:=K))
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

theorem archCoordRadius_lower {R Z : ℝ} (hR : 1 ≤ R) (hZ : 1 ≤ Z) (i : ArchCoordIndex K) :
    Z^(latticeSaving K) ≤ archCoordRadius R Z i := by
  have hn : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  cases i with
  | inl i =>
    exact le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hZ) _) hR
  | inr i =>
    apply le_trans (Real.rpow_le_rpow_of_exponent_le hZ _)
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hZ) _) hR)
    unfold latticeSaving
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem archCoordWidth_product (R Z d : ℝ) (hZ : 0 < Z) :
    (∏ i : ArchCoordIndex K, (2*archCoordRadius R Z i/d)) =
      (2*R/d)^(2*Module.finrank ℚ K)*Z^(5/6:ℝ) := by
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  rw [Fintype.prod_sum_type]
  simp only [archCoordRadius,Finset.prod_const,Finset.card_univ,archCoordinates_index_card]
  rw [show 2*(R*Z^(1/(3*(Module.finrank ℚ K:ℝ))))/d =
    (2*R/d)*Z^(1/(3*(Module.finrank ℚ K:ℝ))) by ring,
    show 2*(R*Z^(1/(2*(Module.finrank ℚ K:ℝ))))/d =
    (2*R/d)*Z^(1/(2*(Module.finrank ℚ K:ℝ))) by ring,mul_pow,mul_pow,mul_mul_mul_comm,
    ← pow_add,← Real.rpow_mul_natCast hZ.le,← Real.rpow_mul_natCast hZ.le,← Real.rpow_add hZ]
  congr 1
  · congr 1
    omega
  · congr 1
    field_simp
    ring

theorem archCoordWidth_proper (R Z d : ℝ) (hR : 1 ≤ R) (hZ : 1 ≤ Z) (hd : 0 < d)
    (hd' : d ≤ 1) (S : Finset (ArchCoordIndex K)) (hS : S ≠ Finset.univ) :
    (∏ i ∈ S, (2*archCoordRadius R Z i/d)) ≤
      (2*R/d)^(2*Module.finrank ℚ K)*Z^(5/6-latticeSaving K) := by
  let w : ArchCoordIndex K → ℝ := fun i => 2*archCoordRadius R Z i/d
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hlow (i : ArchCoordIndex K) : Z^(latticeSaving K) ≤ w i := by
    apply (archCoordRadius_lower hR hZ i).trans
    apply (le_div_iff₀ hd).mpr
    have h0 := (Real.rpow_pos_of_pos hZ0 (latticeSaving K)).le.trans (archCoordRadius_lower hR hZ i)
    nlinarith [mul_le_mul_of_nonneg_left hd' h0]
  have h1 (i : ArchCoordIndex K) : 1 ≤ w i :=
    (Real.one_le_rpow hZ (latticeSaving_pos (K := K)).le).trans (hlow i)
  obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
    by_contra! h
    exact hS (Finset.eq_univ_of_forall h)
  have hs : S ⊆ Finset.univ.erase i := fun v hv => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hv),Finset.mem_univ _⟩
  change (∏ j ∈ S, w j) ≤ _
  apply (Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun j _ => zero_le_one.trans (h1 j))
    (fun j _ _ => h1 j)).trans
  have he := Finset.prod_erase_mul (Finset.univ : Finset (ArchCoordIndex K)) w (Finset.mem_univ i)
  rw [show (∏ j, w j) = (2*R/d)^(2*Module.finrank ℚ K)*Z^(5/6:ℝ) from archCoordWidth_product R Z d hZ0] at he
  rw [Real.rpow_sub hZ0,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hZ0 _)]
  exact (mul_le_mul_of_nonneg_left (hlow i) (Finset.prod_nonneg fun j _ => zero_le_one.trans (h1 j))).trans_eq he

theorem archCoordWidths_sum (R Z d : ℝ) (hR : 1 ≤ R) (hZ : 1 ≤ Z)
    (hd : 0 < d) (hd' : d ≤ 1) :
    (∑ S ∈ (Finset.univ : Finset (ArchCoordIndex K)).powerset.filter (fun S => S ≠ Finset.univ),
      (∏ i ∈ S, 2*archCoordRadius R Z i)/d^S.card) ≤
      (2:ℝ)^(Fintype.card (ArchCoordIndex K))*((2*R/d)^(2*Module.finrank ℚ K)*Z^(5/6-latticeSaving K)) := by
  let B := (2*R/d)^(2*Module.finrank ℚ K)*Z^(5/6-latticeSaving K)
  let S := (Finset.univ : Finset (ArchCoordIndex K)).powerset.filter (fun S => S ≠ Finset.univ)
  change ∑ T ∈ S, _ ≤ _
  calc
    _ ≤ ∑ T ∈ S, B := by
      apply Finset.sum_le_sum
      intro T hT
      rw [← Finset.prod_const (s := T),← Finset.prod_div_distrib]
      exact archCoordWidth_proper R Z d hR hZ hd hd' T (Finset.mem_filter.mp hT).2
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
      have h := Finset.card_le_card (Finset.filter_subset (fun S : Finset (ArchCoordIndex K) => S ≠ Finset.univ)
        (Finset.univ : Finset (ArchCoordIndex K)).powerset)
      rw [Finset.card_powerset,Finset.card_univ] at h
      exact_mod_cast h

set_option maxHeartbeats 1500000 in
theorem archLatticeDiscrepancy (hBW : BarroeroWidmerInput) (a : IntegralContent K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z W : ℝ) (t : ArchPair K) (m : IntegralContent K), 1 ≤ Z →
      latticeDiscrepancy (coordinateLattice a m) {x | archLatticeFamily ((Z,W,t),x)} ≤
        C*Z^(5/6-latticeSaving K) := by
  have hI : Nonempty (ArchCoordIndex K) := by
    have hc : 0 < Fintype.card (index K) := by rw [archCoordinates_index_card]; exact Module.finrank_pos
    let := Fintype.card_pos_iff.mp hc
    infer_instance
  obtain ⟨B,hB,hBW'⟩ := hBW (ArchCoordIndex K) (ArchLatticeParameters K) archLatticeFamily
    archLatticeFamily_definable archLatticeFamily_bounded
  obtain ⟨R,hR,hbox⟩ := archLatticeFamily_box (K := K)
  obtain ⟨d,hd,hd',hsep⟩ := coordinateLattice_separation a
  refine ⟨B*(2:ℝ)^(Fintype.card (ArchCoordIndex K))*(2*R/d)^(2*Module.finrank ℚ K),by positivity,?_⟩
  intro Z W t m hZ
  let l : ArchCoordIndex K → ℝ := fun i => -(archCoordinates K t i)-archCoordRadius R Z i
  let u : ArchCoordIndex K → ℝ := fun i => -(archCoordinates K t i)+archCoordRadius R Z i
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hu : ∀ i, l i ≤ u i := by
    intro i
    have h := (Real.rpow_pos_of_pos hZ0 (latticeSaving K)).le.trans (archCoordRadius_lower hR hZ i)
    dsimp [l,u]
    linarith
  apply (hBW' (Z,W,t) (coordinateLattice a m)).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (projectedLatticeError_le_box _ _ l u (hbox Z W t hZ0) hu hd (hsep m)) hB)
  have he (i : ArchCoordIndex K) : u i-l i = 2*archCoordRadius R Z i := by dsimp [u,l]; ring
  simp_rw [he]
  have hh := archCoordWidths_sum (K := K) R Z d hR hZ hd hd'
  rw [mul_assoc B,mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [mul_assoc]
  convert hh using 1
  congr 1
  ext T
  simp

end SelmerRank
