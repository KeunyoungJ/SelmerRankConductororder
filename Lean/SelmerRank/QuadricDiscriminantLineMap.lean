import SelmerRank.QuadricDeepMass

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace SelmerRank
variable {R S : Type} [CommRing R] [CommRing S]

theorem quadricDiscriminantDirection_map (φ : R →+* S) :
    (fun i=>φ (quadricDiscriminantDirection R i))=quadricDiscriminantDirection S := by
  funext i
  fin_cases i <;> simp [quadricDiscriminantDirection] <;> exact map_ofNat φ _

theorem quadricDiscriminantLine_map (φ : R →+* S) (x : Fin 20 → R) :
    (quadricDiscriminantLine x).map φ=quadricDiscriminantLine (fun i=>φ (x i)) := by
  change Polynomial.mapRingHom φ (quadricDiscriminantLine x)=_
  rw [quadricDiscriminantLine,quadricDiscriminant_map]
  unfold quadricDiscriminantLine
  congr 1
  funext i
  change (C (quadricDiscriminantDirection R i)*X+C (x i)).map φ=_
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
  rw [congrFun (quadricDiscriminantDirection_map φ) i]

theorem quadricDirection_discriminant_int :
    quadricDiscriminant (quadricDiscriminantDirection ℤ)=65229815808 := by
  apply Int.cast_injective (α:=ℚ)
  change (Int.castRingHom ℚ) (quadricDiscriminant (quadricDiscriminantDirection ℤ))=_
  rw [quadricDiscriminant_map,quadricDiscriminantDirection_map,quadricDirection_discriminant]
  norm_num

theorem quadricDirection_discriminant_ring :
    quadricDiscriminant (quadricDiscriminantDirection R)=65229815808 := by
  have h := quadricDiscriminant_map (quadricDiscriminantDirection ℤ) (Int.castRingHom R)
  rw [quadricDiscriminantDirection_map,quadricDirection_discriminant_int] at h
  simpa only [map_ofNat] using h.symm

theorem quadricDiscriminantLine_degree_leading_of_good (x : Fin 20 → R)
    (h : (65229815808:R)≠0) : (quadricDiscriminantLine x).natDegree=24 ∧
      (quadricDiscriminantLine x).leadingCoeff=65229815808 := by
  have ht := quadricDiscriminantLine_top x
  rw [quadricDirection_discriminant_ring] at ht
  exact ht.degree_leading h

end SelmerRank
