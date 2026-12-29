import SelmerRank.HomogeneousDiscriminant

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {n e : ℕ} (D : HomogeneousDiscriminant n e)
variable {R : Type} [CommRing R]

def eval (x : Fin (n+1)→R) : R := MvPolynomial.eval x (D.poly R)

def gradient (i : Fin (n+1)) (x : Fin (n+1)→R) : R :=
  MvPolynomial.eval x (MvPolynomial.pderiv i (D.poly R))

def singular (x : Fin (n+1)→R) : Prop := D.eval x=0 ∧ ∀ i,D.gradient i x=0

def transverse (x : Fin (n+1)→R) : Fin n→R :=
  fun i=>x i.succ-D.directionAt R i.succ*x 0

theorem transverse_decomposition (x : Fin (n+1)→R) :
    x=fun i=>D.directionAt R i*x 0+Fin.cons (α:=fun _=>R) 0 (D.transverse x) i := by
  funext i
  cases i using Fin.cases with
  | zero => simp [D.directionAt_zero]
  | succ i => change x i.succ=D.directionAt R i.succ*x 0+(x i.succ-D.directionAt R i.succ*x 0); ring

theorem transverse_injective (x y : Fin (n+1)→R) (h₁ : x 0=y 0) (h₂ : D.transverse x=D.transverse y) :
    x=y := by
  calc
    x = _ := D.transverse_decomposition x
    _ = _ := by rw [h₁,h₂]
    _ = y := (D.transverse_decomposition y).symm

theorem line_derivative_eval (x : Fin (n+1)→R) (t : R) :
    (D.line x).derivative.eval t=∑ i,D.directionAt R i*D.gradient i
      (fun j=>D.directionAt R j*t+x j) := mvPolynomialAffineLine_derivative_eval _ _ _ _

theorem transverse_root (x : Fin (n+1)→R) (h : D.singular x) :
    let P := D.line (Fin.cons 0 (D.transverse x))
    P.eval (x 0)=0 ∧ P.derivative.eval (x 0)=0 := by
  dsimp only
  rw [D.line_eval,D.line_derivative_eval,← D.transverse_decomposition x]
  change MvPolynomial.eval x (D.poly R)=0 ∧ (∀ i,D.gradient i x=0) at h
  exact ⟨h.1,by simp [h.2]⟩

theorem transverse_resultant_zero {F : Type} [Field F] (he : 0<e)
    (x : Fin (n+1)→F) (h : D.singular x) :
    MvPolynomial.eval (D.transverse x) (D.resultantPolynomial.map (Int.castRingHom F))=0 := by
  rw [D.resultantPolynomial_eval]
  let P := D.line (Fin.cons 0 (D.transverse x))
  have hp : P.natDegree≤e := (D.line_top _).1
  have hd : P.derivative.natDegree≤e-1 := (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le_sub_right hp 1)
  exact polynomialSylvester_commonRoot e (e-1) P P.derivative hp hd (by omega) (x 0)
    (D.transverse_root x h).1 (D.transverse_root x h).2

theorem singular_count {F : Type} [Field F] [Fintype F] (hn : 0<n) (he : 0<e)
    (hgood : (D.leading:F)≠0) (hres : (D.resultant:F)≠0) :
    (Finset.univ.filter fun x : Fin (n+1)→F=>D.singular x).card≤
      e*D.resultantPolynomial.totalDegree*(Fintype.card F)^(n-1) := by
  let S := Finset.univ.filter fun x : Fin (n+1)→F=>D.singular x
  let Q := D.resultantPolynomial.map (Int.castRingHom F)
  let T := Finset.univ.filter fun y : Fin n→F=>MvPolynomial.eval y Q=0
  have hT : T.card≤D.resultantPolynomial.totalDegree*(Fintype.card F)^(n-1) := by
    have hh := mvPolynomial_finite_zero_count n hn Q (D.resultantPolynomial_map_ne_zero hres)
    have hd : Q.totalDegree≤D.resultantPolynomial.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    exact hh.trans (Nat.mul_le_mul_right _ hd)
  have hS := Finset.card_le_mul_card_image_of_maps_to (s:=S) (t:=T) (f:=D.transverse)
    (fun x hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.transverse_resultant_zero he x (Finset.mem_filter.mp hx).2⟩)
    e (by
      intro y hy
      let P := D.line (Fin.cons 0 y)
      have hd : P.natDegree=e := ((D.line_top _).degree_leading hgood).1
      have hP : P≠0 := ne_zero_of_natDegree_gt (n:=0) (hd.symm ▸ he)
      calc
        _ ≤ P.roots.toFinset.card := by
          apply Finset.card_le_card_of_injOn (fun x=>x 0)
          · intro x hx
            change x 0∈P.roots.toFinset
            rw [Multiset.mem_toFinset,Polynomial.mem_roots hP]
            obtain ⟨hs,hxy⟩ := Finset.mem_filter.mp hx
            have hh := (D.transverse_root x (Finset.mem_filter.mp hs).2).1
            rw [hxy] at hh
            exact hh
          · intro x hx z hz h0
            exact D.transverse_injective x z h0 ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm)
        _ ≤ P.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
        _ = e := hd)
  exact hS.trans (by simpa only [Nat.mul_assoc,Nat.mul_comm T.card e] using Nat.mul_le_mul_left e hT)

end SelmerRank.HomogeneousDiscriminant
