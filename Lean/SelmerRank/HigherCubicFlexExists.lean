import SelmerRank.HigherCubicPolar
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz

/-! A common nonzero point of the cubic and its Hessian over an
algebraically closed field, by the height bound for two equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MvPolynomial
open scoped Classical
namespace SelmerRank.HigherRecord
variable {F : Type} [Field F]
local notation "R" => MvPolynomial (Fin 3) F

theorem cubic_origin_height : 3 ≤ (vanishingIdeal F {(0:Fin 3 → F)} : Ideal R).height := by
  let p : R →ₐ[F] R := aeval ![0,X 1,X 2]
  let q : R →ₐ[F] R := aeval ![0,0,X 2]
  let A := RingHom.ker p.toRingHom
  let B := RingHom.ker q.toRingHom
  let D := (vanishingIdeal F {(0:Fin 3 → F)} : Ideal R)
  let : A.IsPrime := RingHom.ker_isPrime _
  let : B.IsPrime := RingHom.ker_isPrime _
  let : D.IsPrime := inferInstanceAs (vanishingIdeal F {(0:Fin 3 → F)} : Ideal R).IsPrime
  have h₁ : (⊥:Ideal R) < A := by
    refine bot_lt_iff_ne_bot.mpr (fun e => ?_)
    have h : X 0 ∈ A := by simp [A,p]
    exact X_ne_zero _ (by rwa [e,Ideal.mem_bot] at h)
  have h₂ : A < B := by
    apply lt_of_le_not_ge
    · intro f hf
      have he : q = (MvPolynomial.aeval ![0,0,X 2]).comp p := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [p,q]
      change q f = 0
      rw [he,AlgHom.comp_apply,show p f = 0 from hf,map_zero]
    · intro h
      have he : X 1 ∈ B := by simp [B,q]
      have h' : p (X 1) = 0 := h he
      simp [p] at h'
  have h₃ : B < D := by
    apply lt_of_le_not_ge
    · intro f hf
      have he : (aeval (0:Fin 3 → F) : R →ₐ[F] F) = (MvPolynomial.aeval (0:Fin 3 → F)).comp q := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [q]
      rw [mem_vanishingIdeal_singleton_iff,he,AlgHom.comp_apply,show q f = 0 from hf,map_zero]
    · intro h
      have he : X 2 ∈ D := by simp [D]
      have h' : q (X 2) = 0 := h he
      simp [q] at h'
  have h₄ := Ideal.height_add_one_le_of_lt_of_isPrime h₁
  have h₅ := Ideal.height_add_one_le_of_lt_of_isPrime h₂
  have h₆ := Ideal.height_add_one_le_of_lt_of_isPrime h₃
  exact (show (3:ℕ∞) ≤ ((⊥:Ideal R).height+1)+1+1 by norm_num).trans
    ((add_le_add_left (add_le_add_left h₄ 1) 1).trans ((add_le_add_left h₅ 1).trans h₆))

theorem cubic_common_nonzero [IsAlgClosed F] (f g : R)
    (hf : eval 0 f = 0) (hg : eval 0 g = 0) :
    ∃ p : Fin 3 → F, p ≠ 0 ∧ eval p f = 0 ∧ eval p g = 0 := by
  let S : Finset R := {f,g}
  let I := Ideal.span (S : Set R)
  have hz : (0 : Fin 3 → F) ∈ zeroLocus F I := by
    rw [show I = Ideal.span (S : Set R) from rfl,zeroLocus_span]
    intro p hp
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact hf
    · exact hg
  have hn : I ≠ ⊤ := fun h => by
    have ht := (mem_zeroLocus_iff.mp hz) 1 (by rw [h]; trivial)
    simp at ht
  have hb : I.height ≤ 2 := by
    exact (Ideal.height_span_le_card_of_span_ne_top hn).trans
      (by exact_mod_cast (show S.card ≤ 2 by unfold S; exact Finset.card_insert_le _ _ |>.trans (by simp)))
  by_contra he
  have hs : zeroLocus F I = {(0:Fin 3 → F)} := by
    refine Set.Subset.antisymm (fun p hp => ?_) (Set.singleton_subset_iff.mpr hz)
    rw [Set.mem_singleton_iff]
    by_contra hp'
    apply he
    rw [show I = Ideal.span (S : Set R) from rfl,zeroLocus_span] at hp
    refine ⟨p,hp',hp f (by simp [S]),hp g (by simp [S])⟩
  have hd : I.radical = vanishingIdeal F {(0:Fin 3 → F)} :=
    (vanishingIdeal_zeroLocus_eq_radical I).symm.trans (congrArg _ hs)
  have ht : I.height = I.radical.height := by
    rw [Ideal.height_eq_inf_minimalPrimes,Ideal.height_eq_inf_minimalPrimes I.radical,
      Ideal.radical_minimalPrimes]
  rw [ht,hd] at hb
  exact (show ¬(3:ℕ∞) ≤ 2 by norm_num) (cubic_origin_height.trans hb)


theorem cubic_flex_exists [IsAlgClosed F] (a : Fin 10 → F) :
    ∃ p : Fin 3 → F, p ≠ 0 ∧ cubicValue a p = 0 ∧ (cubicHessian a p).det = 0 := by
  obtain ⟨p,hp,he,hf⟩ := cubic_common_nonzero (ternaryCubicOfCoeffs a)
    (ternaryCubicOfCoeffs (ternaryCubicHessianCoeffs a))
    (by simp [ternaryCubicOfCoeffs]) (by simp [ternaryCubicOfCoeffs])
  refine ⟨p,hp,he,?_⟩
  rw [show p = ![p 0,p 1,p 2] by funext i; fin_cases i <;> rfl,ternaryCubicHessianCoeffs_eq] at hf
  exact hf


end SelmerRank.HigherRecord
