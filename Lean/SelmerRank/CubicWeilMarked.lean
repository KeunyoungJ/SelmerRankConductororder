import SelmerRank.CubicWeilArrow

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open Matrix NumberField
open scoped Classical MatrixGroups NumberField nonZeroDivisors

namespace SelmerRank.CubicWeilFinite

variable {K : Type} [Field K] [NumberField K]

/-- The content of the pair is (x)/A + (y)/B.  Its inverse is the
largest fractional ideal I for which both xI ⊆ A and yI ⊆ B. -/
theorem weighted_bezout (A B : IdealUnit K) (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (I : IdealUnit K) (r s : K), x*r+y*s=1 ∧ x ∈ (A/I).val ∧ y ∈ (B/I).val ∧
      r ∈ (I/A).val ∧ s ∈ (I/B).val := by
  let P (z : K) : NFFractionalIdeal K := FractionalIdeal.spanSingleton (𝓞 K)⁰ z
  let D := P x * (A⁻¹).val + P y * (B⁻¹).val
  have hl : P x * (A⁻¹).val ≤ D := by
    rw [show D = P x * (A⁻¹).val ⊔ P y * (B⁻¹).val from rfl]
    exact le_sup_left
  have hr : P y * (B⁻¹).val ≤ D := by
    rw [show D = P x * (A⁻¹).val ⊔ P y * (B⁻¹).val from rfl]
    exact le_sup_right
  have hn : D ≠ 0 := by
    intro hz
    rw [hz] at hl hr
    rcases h with hx|hy
    · exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (A⁻¹).ne_zero
        (le_antisymm hl (FractionalIdeal.zero_le _))
    · exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy) (B⁻¹).ne_zero
        (le_antisymm hr (FractionalIdeal.zero_le _))
  let I : IdealUnit K := (Units.mk0 D hn)⁻¹
  have hi : D * I.val = 1 := by
    rw [show D = (Units.mk0 D hn).val from rfl,← Units.val_mul]
    exact congrArg Units.val (mul_inv_cancel (Units.mk0 D hn))
  have hi' (L : IdealUnit K) (z : K) (hz : P z * (L⁻¹).val ≤ D) :
      z ∈ (L/I).val := by
    apply FractionalIdeal.spanSingleton_le_iff_mem.mp
    have hh := mul_le_mul_right hz L.val
    rw [mul_left_comm L.val (P z),← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] at hh
    rw [div_eq_mul_inv,Units.val_mul,show (I⁻¹).val=D by unfold I; rw [inv_inv]; rfl]
    exact hh
  have he : P x * (I/A).val + P y * (I/B).val = 1 := by
    rw [← hi,show D = P x * (A⁻¹).val + P y * (B⁻¹).val from rfl,
      add_mul,div_eq_mul_inv,div_eq_mul_inv,Units.val_mul,Units.val_mul]
    ac_rfl
  have hm : (1:K) ∈ P x * (I/A).val + P y * (I/B).val := by
    rw [he]
    exact FractionalIdeal.one_mem_one (𝓞 K)⁰
  obtain ⟨a,ha,b,hb,he'⟩ := (FractionalIdeal.mem_add _ _ _).mp hm
  obtain ⟨r,hr',rfl⟩ := FractionalIdeal.mem_singleton_mul.mp ha
  obtain ⟨s,hs',rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hb
  exact ⟨I,r,s,he',hi' A x hl,hi' B y hr,hr',hs'⟩


private theorem mem_neg {x : K} {I : IdealUnit K} (h : x ∈ I.val) : -x ∈ I.val :=
  (I.val : Submodule (𝓞 K) K).neg_mem h

theorem pair_reduce (A B : IdealUnit K) (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (I J : IdealUnit K) (H : GL (Fin 2) K), Arrow ![A,B] ![I,J] H ∧
      H.val 0 0 = x ∧ H.val 1 0 = y := by
  obtain ⟨I,r,s,he,hx,hy,hr,hs⟩ := weighted_bezout A B x y h
  let J := A*B/I
  let H := GeneralLinearGroup.mkOfDetNeZero !![x,-s; y,r] (by
    rw [Matrix.det_fin_two]
    change x*r - (-s)*y ≠ 0
    rw [neg_mul,sub_neg_eq_add,mul_comm s y,he]
    exact one_ne_zero)
  let G := GeneralLinearGroup.mkOfDetNeZero !![r,s; -y,x] (by
    rw [Matrix.det_fin_two]
    change r*x - s*(-y) ≠ 0
    rw [mul_neg,sub_neg_eq_add,mul_comm s y,mul_comm r x,he]
    exact one_ne_zero)
  have hG : H⁻¹ = G := by
    apply inv_eq_of_mul_eq_one_right
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [G,H,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | linear_combination he | ring
  refine ⟨I,J,H,⟨?_,?_⟩,rfl,rfl⟩
  · simp only [Maps,Fin.forall_fin_two]
    change (x ∈ (A/I).val ∧ -s ∈ (A/J).val) ∧ y ∈ (B/I).val ∧ r ∈ (B/J).val
    rw [show A/J=I/B by unfold J; rw [div_div_eq_mul_div,mul_div_mul_left_eq_div],
      show B/J=I/A by unfold J; rw [div_div_eq_mul_div,mul_comm A B,mul_div_mul_left_eq_div]]
    exact ⟨⟨hx,mem_neg hs⟩,hy,hr⟩
  · rw [hG]
    simp only [Maps,Fin.forall_fin_two]
    change (r ∈ (I/A).val ∧ s ∈ (I/B).val) ∧ -y ∈ (J/A).val ∧ x ∈ (J/B).val
    rw [show J/A=B/I by unfold J; rw [div_right_comm,mul_div_cancel_left],
      show J/B=A/I by unfold J; rw [div_right_comm,mul_div_cancel_right]]
    exact ⟨⟨hr,hs⟩,mem_neg hy,hx⟩

private def up (H : GL (Fin 2) K) : GL (Fin 3) K :=
  GeneralLinearGroup.mkOfDetNeZero
    !![H.val 0 0,H.val 0 1,0; H.val 1 0,H.val 1 1,0; 0,0,1] (by
      simpa [Matrix.det_fin_two,Matrix.det_fin_three] using H.det_ne_zero)

omit [NumberField K] in
private theorem up_inv (H : GL (Fin 2) K) : (up H)⁻¹ = up H⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  have hh (i j : Fin 2) : (H.val * (H⁻¹).val) i j = (1 : Matrix (Fin 2) (Fin 2) K) i j := by
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  simp [Matrix.mul_apply,Fin.sum_univ_two] at hh
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [up,Matrix.mul_apply,Fin.sum_univ_three] <;> first
      | exact hh.1.1 | exact hh.1.2 | exact hh.2.1 | exact hh.2.2

private theorem maps_up {A B I J : IdealUnit K} (C : IdealUnit K) {H : GL (Fin 2) K}
    (h : Maps ![A,B] ![I,J] H) : Maps ![A,B,C] ![I,J,C] (up H) := by
  have hc : (1:K) ∈ (C/C).val := by
    rw [div_self',Units.val_one]
    exact FractionalIdeal.one_mem_one (𝓞 K)⁰
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact h 0 0 | exact h 0 1 | exact h 1 0 | exact h 1 1 | exact hc
    | exact FractionalIdeal.zero_mem _

private theorem arrow_up {A B I J : IdealUnit K} (C : IdealUnit K) {H : GL (Fin 2) K}
    (h : Arrow ![A,B] ![I,J] H) : Arrow ![A,B,C] ![I,J,C] (up H) :=
  ⟨maps_up C h.1,by rw [up_inv]; exact maps_up C h.2⟩


theorem lower_arrow {A : IdealUnit K} {L M : Lower K} {H : GL (Fin 2) K}
    (h : Arrow L M H) : Arrow (split A L) (split A M) (block 0 H) :=
  (arrow_block_iff _ _ _ _ _ _).mpr ⟨rfl,fun _ => FractionalIdeal.zero_mem _,h⟩

private theorem reduce_tail (L : Lower K) (x y : K) :
    ∃ (M : Lower K) (H : GL (Fin 2) K) (t : K), Arrow L M H ∧
      H.val 0 0 * t = x ∧ H.val 1 0 * t = y := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · obtain ⟨I,J,H,hH,hx,hy⟩ := pair_reduce (L 0) (L 1) x y h
    rw [show ![L 0,L 1] = L by funext i; fin_cases i <;> rfl] at hH
    exact ⟨![I,J],H,1,hH,by rw [mul_one,hx],by rw [mul_one,hy]⟩
  · push Not at h
    exact ⟨L,1,0,Arrow.one _,by rw [mul_zero,h.1],by rw [mul_zero,h.2]⟩

theorem nonzero_reduce (A : Ideals 3 K) (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ (I : IdealUnit K) (L : Lower K) (g : GL (Fin 3) K),
      Arrow A (split I L) g ∧ g.val *ᵥ e₁ K = x := by
  obtain ⟨M,H,t,hH,h₁,h₂⟩ := reduce_tail ![A 1,A 2] (x 1) (x 2)
  have h : x 0 ≠ 0 ∨ t ≠ 0 := by
    by_contra! hh
    rw [hh.2,mul_zero] at h₁ h₂
    exact hx (by funext i; fin_cases i; exact hh.1; exact h₁.symm; exact h₂.symm)
  obtain ⟨I,J,G,hG,hx₀,ht⟩ := pair_reduce (A 0) (M 0) (x 0) t h
  refine ⟨I,![J,M 1],block 0 H * up G,?_,?_⟩
  · have hleft := lower_arrow (A:=A 0) hH
    rw [show split (A 0) ![A 1,A 2] = A by funext i; fin_cases i <;> rfl,
      show split (A 0) M = ![A 0,M 0,M 1] by funext i; fin_cases i <;> rfl] at hleft
    exact hleft.mul (arrow_up (M 1) hG)
  · rw [e₁,Matrix.mulVec_single_one]
    funext i
    fin_cases i <;> simp [up,block,hx₀,ht,h₁,h₂]

/-- Reduction of every nonzero integral marked vector by a rational matrix.
No principality or primitivity assumption is needed. -/
theorem marked_reduce (A : Ideals 3 K) (x : Fin 3 → K) (hx : x ≠ 0) (hm : VecMem A x) :
    ∃ (J : IntegralContent K) (L : Lower K) (g : GL (Fin 3) K),
      Arrow A (split (first J) L) g ∧ g.val *ᵥ e₁ K = x := by
  obtain ⟨I,L,g,hg,he⟩ := nonzero_reduce A x hx
  have hu : (1:K) ∈ I.val := (vecMem_e₁ I L).mp
    ((hg.mem_iff _).mp (by rw [he]; exact hm))
  obtain ⟨J,rfl,_⟩ := (first_exact I).mp hu
  exact ⟨J,L,g,hg,he⟩


/-- Comparison of two marked reductions is precisely a lower isomorphism
and a row shear at the same integral ideal. -/
theorem marked_compare {A B : Ideals 3 K} {J J' : IntegralContent K} {L M : Lower K}
    {g g' γ : GL (Fin 3) K} (hg : Arrow A (split (first J) L) g)
    (hg' : Arrow B (split (first J') M) g') (hγ : Arrow A B γ)
    (he : γ.val *ᵥ (g'.val *ᵥ e₁ K) = g.val *ᵥ e₁ K) :
    J = J' ∧ ∃ (r : Fin 2 → K) (H : GL (Fin 2) K), γ*g' = g*block r H ∧
      (∀ i, r i ∈ (first J / M i).val) ∧ Arrow L M H := by
  have h := hg.inv.mul (hγ.mul hg')
  have hx : (g⁻¹ * (γ*g')).val *ᵥ e₁ K = e₁ K := by
    rw [Units.val_mul,Units.val_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,
      Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec]
  obtain ⟨hj,r,H,hb,hr,hH⟩ := (marked_arrow_iff _ _ _ _ _).mp ⟨h,hx⟩
  exact ⟨hj,r,H,by rw [← hb,mul_inv_cancel_left],hr,hH⟩

end SelmerRank.CubicWeilFinite
