import SelmerRank.HigherResidueBox

/-! Pass a sparse residue condition to the integral box for the
exceptional rational orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant

variable {K : Type} [Field K] [NumberField K] {d e k c : ℕ} {b ε s β η : ℝ}

theorem sparse_exponent (hd : 0 < d) (he : 0 < e) (hde : 6*d = 5*e)
    (h : BadPowers d e (Module.finrank ℚ K) k c b ε s β η) :
    boxExponent e (Module.finrank ℚ K) ε * (d*(Module.finrank ℚ K:ℝ)-1/8) ≤
      5/6 - 1/(16*(e:ℝ)*Module.finrank ℚ K) := by
  let N := (Module.finrank ℚ K:ℝ)
  have hN : 0 < N := by unfold N; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hde' : 6*(d:ℝ) = 5*e := by exact_mod_cast hde
  have hε := h.window.eps_pos
  have h₁ : 6*b < κ e (Module.finrank ℚ K)/2 := by
    have hA : (3:ℝ) ≤ ((2*k*d+3:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left _ _
    linarith [h.window.saving,mul_le_mul_of_nonneg_left hA h.window.positive.le]
  have h₂ : 6*b*N < 1/(4*(e:ℝ)) := by
    unfold κ at h₁
    change 6*b < 1/(2*(e:ℝ)*N)/2 at h₁
    field_simp at h₁ ⊢
    linarith
  have he₁ : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have h₃ : 5*d*ε*N ≤ 1/16 := by
    nlinarith [mul_le_mul_of_nonneg_right h.window.band hN.le,
      (lt_div_iff₀ (by positivity : 0 < 4*(e:ℝ))).mp h₂,
      mul_le_mul_of_nonneg_right he₁ (mul_nonneg h.window.positive.le hN.le)]
  change (1+5*ε)/((e:ℝ)*N) * (d*N-1/8) ≤ 5/6-1/(16*e*N)
  field_simp
  nlinarith [congrArg (· * N) hde']


theorem sparse_box (hd : 0 < d) (he : 0 < e) (hde : 6*d = 5*e)
    (h : BadPowers d e (Module.finrank ℚ K) k c b ε s β η)
    (D : (Fin d → 𝓞 K) → Prop) (L : ℕ)
    (hL : ∀ p : ℕ, p.Prime → L ≤ p → ∀ v : FinitePrime K, (p:𝓞 K) ∈ v.asIdeal →
      ∃ A : Set (Fin d → LocalResidue v),
        64*A.ncard ≤ 63*(Nat.card (LocalResidue v))^d ∧
        ∀ x, D x → (fun i => residueMap v (x i)) ∈ A)
    (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ Z : ℝ, 1 ≤ Z →
      let T := {z : Fin d → 𝓞 K | (∀ i, z i ∈ integralArchBox
        (R*Z^(boxExponent e (Module.finrank ℚ K) ε))) ∧ D z}
      T.Finite ∧ (T.ncard:ℝ) ≤ M*Z^(5/6 - 1/(16*(e:ℝ)*Module.finrank ℚ K)) := by
  obtain ⟨C,hC,hcount⟩ := ResidueBox.integral_bound K d L
  obtain ⟨H,hH,hcoord⟩ := CubicPoint.cubicSectionCoord K
  let r := max 1 (H*R)
  let α := boxExponent e (Module.finrank ℚ K) ε
  let m := (d:ℝ)*(Module.finrank ℚ K:ℝ)-1/8
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  have hε := h.window.eps_pos
  have hN : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hα : 0 < α := by unfold α boxExponent; positivity
  refine ⟨C*r^m,by positivity,fun Z hZ => ?_⟩
  have hZ' := zero_lt_one.trans_le hZ
  let T := {z : Fin d → 𝓞 K | (∀ i, z i ∈ integralArchBox (R*Z^α)) ∧ D z}
  have ht : T.Finite := (Set.Finite.pi' (fun _ : Fin d =>
    integralArchBox_finite (K:=K) (R*Z^α) (by positivity))).subset fun _ hx => hx.1
  refine ⟨ht,?_⟩
  have hb : 1 ≤ r*Z^α := one_le_mul_of_one_le_of_one_le hr (Real.one_le_rpow hZ hα.le)
  have hT := hcount _ hb ht.toFinset (by
    rintro x hx ⟨i,j⟩
    have hi : ‖NumberField.mixedEmbedding K (x i:K)‖ ≤ R*Z^α := (ht.mem_toFinset.mp hx).1 i
    apply (hcoord _ j).trans
    refine (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hH)).trans ?_
    rw [←mul_assoc H R]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by
    intro p hp hl _
    obtain ⟨v,hv⟩ := CubicPoint.cubicSectionPrime (K:=K) p hp
    obtain ⟨A,hA,ha⟩ := hL p hp hl v hv
    let f := Equiv.piCongrRight (fun _ : Fin d => (localResidueFieldEquiv v).toEquiv)
    refine ⟨v,hv,f ⁻¹' A,?_,fun x hx => ha _ (ht.mem_toFinset.mp hx).2⟩
    rw [Set.ncard_preimage_of_injective_subset_range f.injective
      (by rw [f.range_eq_univ]; exact Set.subset_univ _),
      Nat.card_congr (localResidueFieldEquiv v).toEquiv]
    exact hA)
  rw [Set.ncard_eq_toFinset_card _ ht]
  refine hT.trans ?_
  rw [Real.mul_rpow hr'.le (by positivity),←Real.rpow_mul hZ'.le,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (sparse_exponent hd he hde h))
    (by positivity)

end SelmerRank.HigherRecord
