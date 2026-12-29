import SelmerRank.HigherPencilPairs

/-! Two incidence moments bound the proportion of quartic resolvents
with a rational projective root over a finite field. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F] [Fintype F]

theorem pencil_saving (q a b : ℕ) (hq : 100 ≤ q)
    (h : 4*a + q*(q-1)*(q^18 - 18*q^17) ≤ 4*q*(q^6*(q^3+q^2+q+1)*q^10))
    (hb : b ≤ q^6*(q^3+q^2+q+1)*q^10) :
    64*(a+b) ≤ 63*q^20 := by
  have h₁ : 1 ≤ q := by omega
  have h₂ : 18*q^17 ≤ q^18 := by
    rw [show q^18 = q*q^17 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 4*a + q*(q-1)*(q^18 - 18*q^17) + 4*b ≤ 4*q*(q^6*(q^3+q^2+q+1)*q^10) +
      4*(q^6*(q^3+q^2+q+1)*q^10) := Nat.add_le_add h (by gcongr)
  have hc : 100 ≤ (q:ℝ) := by exact_mod_cast hq
  have hn : 0 < (q:ℝ) := by linarith
  have h₄ : 4*(a:ℝ) + q*((q:ℝ)-1)*((q:ℝ)^18-18*(q:ℝ)^17) + 4*(b:ℝ) ≤
      4*q*(q^6*(q^3+q^2+q+1)*q^10) + 4*(q^6*(q^3+q^2+q+1)*q^10) := by
    have ht := (Nat.cast_le (α:=ℝ)).mpr h₃
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h₁,Nat.cast_sub h₂,
      Nat.cast_ofNat,Nat.cast_one] using ht
  have hl : 64*((a:ℝ)+b) ≤ 63*(q:ℝ)^20 := by
    have hs : (q:ℝ)^3 ≤ (q:ℝ)^4/100 := by nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hn.le 3)]
    have ht : (q:ℝ)^2 ≤ (q:ℝ)^3/100 := by nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hn.le 2)]
    have hu : (q:ℝ) ≤ (q:ℝ)^2/100 := by nlinarith [mul_le_mul_of_nonneg_right hc hn.le]
    have hv : 1 ≤ (q:ℝ)/100 := by linarith
    have hz : 4*((q:ℝ)+1)*((q:ℝ)^3+(q:ℝ)^2+q+1) - (q:ℝ)^2*((q:ℝ)-1)*((q:ℝ)-18) ≤
        63/16*(q:ℝ)^4 := by
      nlinarith
    have ht' := mul_le_mul_of_nonneg_right hz (pow_nonneg hn.le 16)
    linarith
  exact_mod_cast hl


theorem pencil_projective_card (h₂ : (2:F) ≠ 0) (hq : 100 ≤ Fintype.card F) :
    64 * (Finset.univ.filter fun x : Fin 20 → F => (resolvent x).projectiveRoots.Nonempty).card ≤
      63 * Fintype.card F^20 := by
  let A := Finset.univ.filter fun x : Fin 20 → F => (pencilAffine x).Nonempty
  let B := Finset.univ.filter fun x : Fin 20 → F => (quadricCoordinates x).1.det = 0
  have hc : (Finset.univ.filter fun x : Fin 20 → F => (resolvent x).projectiveRoots.Nonempty).card ≤
      A.card + B.card := by
    apply le_trans _ (Finset.card_union_le A B)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hx).2
    have hn : (16:F) ≠ 0 := by rw [show (16:F) = 2^4 by norm_num]; exact pow_ne_zero _ h₂
    rcases projectivePoint_eq_infinity_or_affine p with hInf|⟨a,ha⟩
    · rw [hInf,projectiveInfinity,BinaryQuartic.mem_projectiveRoots_mk] at hp
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,resolvent,quadricResolventQuartic_eval,
        quadricResolvent,one_smul,zero_smul,add_zero] at hp
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mul_eq_zero.mp hp).resolve_left hn⟩)
    · rw [ha,BinaryQuartic.mem_projectiveRoots_affine,resolvent,quadricResolventQuartic_eval,
        quadricResolvent,one_smul,add_comm] at hp
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(mul_eq_zero.mp hp).resolve_left hn⟩⟩)
  refine (Nat.mul_le_mul_left _ hc).trans (pencil_saving _ _ _ hq ?_ pencil_infinity_count)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => pencil_pairs_upper h₂ x)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole] at h
  exact (Nat.add_le_add_left (pencil_second_moment h₂) _).trans (h.trans
    ((Nat.mul_le_mul_left _ pencil_first_moment).trans_eq (by ring)))

end SelmerRank.HigherRecord
