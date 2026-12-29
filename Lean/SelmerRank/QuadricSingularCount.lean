import SelmerRank.QuadricShearCoordinates
import SelmerRank.MvPolynomialFiniteZeroCount

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank

def quadricResultantDegree : ℕ := quadricResultantPolynomial.totalDegree

variable {F : Type} [Field F] [Fintype F]

/-- The actual singular discriminant locus for Gram matrix pairs has
codimension-two counting bounds outside a fixed finite exceptional set. -/
theorem quadricSingular_count (hgood : (65229815808:F)≠0)
    (hres : (quadricSquarefreeIntegerResultant:F)≠0) :
    (Finset.univ.filter fun x : Fin 20 → F=>quadricSingularDiscriminant x).card ≤
      24*quadricResultantDegree*(Fintype.card F)^18 := by
  let S := Finset.univ.filter fun x : Fin 20 → F=>quadricSingularDiscriminant x
  let Q := MvPolynomial.map (Int.castRingHom F) quadricResultantPolynomial
  let T := Finset.univ.filter fun y : Fin 19 → F=>MvPolynomial.eval y Q=0
  have hT : T.card≤quadricResultantDegree*(Fintype.card F)^18 := by
    have h := mvPolynomial_finite_zero_count 19 (by decide) Q (quadricResultantPolynomial_map_ne_zero hres)
    have hd : Q.totalDegree≤quadricResultantDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    exact h.trans (Nat.mul_le_mul_right _ hd)
  have hS := Finset.card_le_mul_card_image_of_maps_to (s:=S) (t:=T)
    (f:=quadricTransverseCoordinates) (fun x hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      quadricTransverseCoordinates_resultant_zero x (Finset.mem_filter.mp hx).2⟩) 24 (by
      intro y hy
      let P := quadricDiscriminantLine (Fin.cons 0 y)
      have hd := (quadricDiscriminantLine_degree_leading_of_good (Fin.cons 0 y) hgood).1
      have hP : P≠0 := by
        intro h
        change P.natDegree=24 at hd
        rw [h,natDegree_zero] at hd
        omega
      calc
        _ ≤ P.roots.toFinset.card := by
          apply Finset.card_le_card_of_injOn (fun x=>x 0)
          · intro x hx
            change x 0 ∈ P.roots.toFinset
            rw [Multiset.mem_toFinset,Polynomial.mem_roots hP]
            obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
            have hh := (quadricTransverseCoordinates_root x (Finset.mem_filter.mp hs).2).1
            rw [he] at hh
            exact hh
          · intro x hx z hz he
            exact quadricTransverseCoordinates_injective x z he
              ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm)
        _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
        _ = 24 := hd)
  change S.card≤_
  exact hS.trans (by simpa only [Nat.mul_assoc,Nat.mul_comm T.card 24] using Nat.mul_le_mul_left 24 hT)

end SelmerRank
