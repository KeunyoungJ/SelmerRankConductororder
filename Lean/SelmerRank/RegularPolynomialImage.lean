import SelmerRank.RegularPolynomialFiber
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MvPolynomial Matrix
open scoped Classical

namespace SelmerRank
variable {R : Type} [CommRing R] {n : ℕ}

def polynomialJacobian (p : Fin n→MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (Matrix.of fun i j=>pderiv j (p i)).det

theorem totalDegree_map_le' {k : Type} [CommRing k] (φ : R→+*k)
    (p : MvPolynomial (Fin n) R) : (p.map φ).totalDegree≤p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset φ p)

theorem polynomialJacobian_eval {k : Type} [Field k] (φ : R→+*k)
    (p : Fin n→MvPolynomial (Fin n) R) (x : Fin n→k) :
    eval x (map φ (polynomialJacobian p)) =
      (Matrix.of fun i j=>eval x (pderiv j (map φ (p i)))).det := by
  rw [polynomialJacobian,RingHom.map_det,RingHom.map_det]
  congr 1
  ext i j
  change eval x (map φ (pderiv j (p i)))=eval x (pderiv j (map φ (p i)))
  rw [pderiv_map]

/-- A square polynomial map with a nonzero Jacobian at even one point
has many distinct image points over sufficiently large finite fields.
Both constants are chosen over the parameter ring. -/
theorem regularPolynomialImage_bound (p : Fin n→MvPolynomial (Fin n) R) :
    ∃ M D : ℕ, ∀ {k : Type} [Field k] [Fintype k] (φ : R→+*k) (a : Fin n→k),
      2*D<Fintype.card k →
      (Matrix.of fun i j=>eval a (pderiv j (map φ (p i)))).det≠0 →
      (Fintype.card k)^n ≤ 2*M*(Finset.univ.image
        (fun x : Fin n→k=>fun i=>eval x (map φ (p i)))).card := by
  obtain ⟨M,hM⟩ := regularFiber_bound p
  refine ⟨M,(polynomialJacobian p).totalDegree,?_⟩
  intro k _ _ φ a hq ha
  let d := (polynomialJacobian p).map φ
  let N := Fintype.card k
  let X := Finset.univ (α:=Fin n→k)
  let bad := X.filter fun x=>eval x d=0
  let reg := X.filter fun x=>eval x d≠0
  let f (x : Fin n→k) (i : Fin n) := eval x (map φ (p i))
  have hd : d≠0 := by
    intro h
    apply ha
    rw [←polynomialJacobian_eval φ p a]
    change eval a d=0
    rw [h,map_zero]
  have hn : 0<N := by dsimp [N]; exact Fintype.card_pos
  have hdeg : d.totalDegree≤(polynomialJacobian p).totalDegree := totalDegree_map_le' φ _
  have hbad₀ := schwartz_zippel_totalDegree hd (Finset.univ (α:=k))
  rw [Fintype.piFinset_univ,Finset.card_univ] at hbad₀
  change (bad.card:ℚ≥0)/(N^n:ℚ≥0)≤d.totalDegree/N at hbad₀
  have hbad₁ : (bad.card:ℚ≥0)/(N^n:ℚ≥0)≤1/2 := by
    refine hbad₀.trans ?_
    have hq' : 2*d.totalDegree≤N := by dsimp [N]; omega
    apply (div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)).mpr
    norm_num
    exact_mod_cast (by omega : d.totalDegree*2≤N)
  have hbad₂ := (div_le_div_iff₀ (by exact_mod_cast pow_pos hn n) (by norm_num : (0:ℚ≥0)<2)).mp hbad₁
  have hbad : 2*bad.card≤N^n := by
    have hh : (bad.card:ℚ≥0)*2≤(N:ℚ≥0)^n := by simpa using hbad₂
    exact_mod_cast (show (2:ℚ≥0)*bad.card≤(N:ℚ≥0)^n by rwa [mul_comm])
  have hsum : bad.card+reg.card=N^n := by
    calc
      _ = X.card := Finset.card_filter_add_card_filter_not (s:=X) (p:=fun x=>eval x d=0)
      _ = N^n := by simp [X,N]
  have hreg : N^n≤2*reg.card := by omega
  have himage : reg.card≤M*(reg.image f).card := by
    apply Finset.card_le_mul_card_image _ _
    intro y _
    apply hM φ y _
    · intro x hx i
      exact congrFun (Finset.mem_filter.mp hx).2 i
    · intro x hx
      rw [←polynomialJacobian_eval φ p x]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  calc
    _ ≤ 2*reg.card := hreg
    _ ≤ 2*(M*(reg.image f).card) := Nat.mul_le_mul_left 2 himage
    _ ≤ _ := by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_left (2*M) (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _)))

end SelmerRank
