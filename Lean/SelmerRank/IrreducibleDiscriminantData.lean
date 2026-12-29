import SelmerRank.GenericDiscriminantLine

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Polynomial Matrix
open scoped Classical BigOperators

namespace SelmerRank
variable {n e : ℕ}

theorem genericDiscriminantResultant_ne_zero {F : Type} [Field F] [CharZero F]
    (u : Fin n→F) {P : MvPolynomial (Fin (n+1)) F} (h : P.IsHomogeneous e)
    (hirr : Irreducible P) (he : 2≤e) (hlead : MvPolynomial.eval (Fin.cons 1 u) P≠0) :
    genericDiscriminantResultant u P e≠0 := by
  let A := MvPolynomial (Fin n) F
  let L := FractionRing A
  let p := genericDiscriminantLine u P
  have hn : (MvPolynomial.C (MvPolynomial.eval (Fin.cons 1 u) P):A)≠0 := by
    simpa using hlead
  have hd := (genericDiscriminantLine_top u h).degree_leading hn
  have hi := genericDiscriminantLine_irreducible u hirr
  let q := p.map (algebraMap A L)
  have hq : q.natDegree=e := (natDegree_map_eq_of_injective (IsFractionRing.injective A L) p).trans hd.1
  have hiq : Irreducible q :=
    (hi.isPrimitive (by rw [hd.1]; omega)).irreducible_iff_irreducible_map_fraction_map.mp hi
  have hder : q.derivative.natDegree=e-1 := by
    have hcoeff : q.derivative.coeff (e-1)≠0 := by
      rw [coeff_derivative,show e-1+1=e by omega,← hq,coeff_natDegree]
      have hce : ((q.natDegree-1:ℕ):L)+1≠0 := by
        have hh : q.natDegree-1+1=q.natDegree := by omega
        have hh' := congrArg (fun k : ℕ=>(k:L)) hh
        push_cast at hh'
        rw [hh',hq]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hiq.ne_zero) hce
    exact le_antisymm ((natDegree_derivative_le q).trans_eq (by rw [hq])) (le_natDegree_of_ne_zero hcoeff)
  have hcop : IsCoprime q q.derivative := by
    rcases hiq.isCoprime_or_dvd q.derivative with hh|hh
    · exact hh
    · have hne : q.derivative≠0 := by intro hz; rw [hz,natDegree_zero] at hder; omega
      have hh' := natDegree_le_of_dvd hh hne
      omega
  have hdet := polynomialSylvester_det_ne_zero_of_isCoprime e (e-1) (by omega) (by omega) q q.derivative hq hder hcop
  intro hz
  have hh := congrArg (algebraMap A L) hz
  change algebraMap A L ((polynomialSylvester e (e-1) p p.derivative).det)=algebraMap A L 0 at hh
  rw [RingHom.map_det] at hh
  change ((polynomialSylvester e (e-1) p p.derivative).map (algebraMap A L)).det=algebraMap A L 0 at hh
  rw [polynomialSylvester_map,← Polynomial.derivative_map,map_zero] at hh
  exact hdet hh

/-- For any actual integral homogeneous polynomial irreducible over Q,
a unimodular integral shear and a squarefree transverse line exist.
The two integers controlling the bad residue places are then fixed. -/
theorem exists_homogeneousDiscriminant_of_irreducible (P : MvPolynomial (Fin (n+1)) ℤ)
    (h : P.IsHomogeneous e) (he : 2≤e)
    (hirr : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) P)) :
    ∃ D : HomogeneousDiscriminant n e,D.polynomial=P := by
  have hne : P≠0 := fun hz=>hirr.ne_zero (by rw [hz,map_zero])
  obtain ⟨u,hu⟩ := homogeneous_exists_direction P h hne
  let φ := Int.castRingHom ℚ
  let u' : Fin n→ℚ := fun i=>φ (u i)
  have hlead : MvPolynomial.eval (Fin.cons 1 u') (MvPolynomial.map φ P)≠0 := by
    rw [MvPolynomial.eval_map]
    have heval : φ (MvPolynomial.eval (Fin.cons 1 u) P)=
        MvPolynomial.eval₂ φ (Fin.cons 1 u') P := by
      rw [← MvPolynomial.eval₂_id,MvPolynomial.hom_eval₂,RingHom.comp_id]
      congr 1
      funext i
      cases i using Fin.cases <;> simp [u']
    rw [← heval]
    intro hz
    apply hu
    exact Int.cast_injective (hz.trans (map_zero φ).symm)
  have hres : genericDiscriminantResultant u P e≠0 := by
    intro hz
    have hh := congrArg (MvPolynomial.map φ) hz
    rw [genericDiscriminantResultant_map,map_zero] at hh
    exact genericDiscriminantResultant_ne_zero u' (h.map φ) hirr he hlead hh
  have hbase : ∃ y : Fin n→ℤ,MvPolynomial.eval y (genericDiscriminantResultant u P e)≠0 := by
    by_contra hh
    push Not at hh
    exact hres (MvPolynomial.funext fun y=>by rw [hh y,map_zero])
  obtain ⟨y,hy⟩ := hbase
  refine ⟨⟨P,h,Fin.cons 1 u,rfl,hu,y,?_⟩,rfl⟩
  have hh := genericDiscriminantResultant_specialize u P e (RingHom.id ℤ) y
  rw [MvPolynomial.eval₂_id,MvPolynomial.map_id] at hh
  exact fun hz=>hy (hh.trans hz)

end SelmerRank
