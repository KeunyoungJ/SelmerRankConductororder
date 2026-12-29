import SelmerRank.CubicChartInvariants
import SelmerRank.RepresentationDiagonal

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank
variable {R : Type} [CommRing R]

def cubicDiagonalCoeffs (d : Fin 3→R) (a : Fin 10→R) : Fin 10→R :=
  fun i=>(∏ j,d j^cubicCoefficientExponents i j)*a i

theorem cubicDiagonalCoeffs_formula (d : Fin 3→R) (a : Fin 10→R) :
    cubicDiagonalCoeffs d a=
      ![d 0^3*a 0,d 0^2*d 1*a 1,d 0^2*d 2*a 2,d 0*d 1^2*a 3,
        d 0*d 1*d 2*a 4,d 0*d 2^2*a 5,d 1^3*a 6,d 1^2*d 2*a 7,
        d 1*d 2^2*a 8,d 2^3*a 9] := by
  funext i
  fin_cases i <;> simp [cubicDiagonalCoeffs,cubicCoefficientExponents,Fin.prod_univ_three]

theorem cubicDiagonal_c4 (d : Fin 3→R) (a : Fin 10→R) :
    ternaryCubic_c4 (cubicDiagonalCoeffs d a)=(∏ j,d j)^4*ternaryCubic_c4 a := by
  rw [cubicDiagonalCoeffs_formula]
  simp [ternaryCubic_c4,Fin.prod_univ_three]
  ring

theorem cubicDiagonal_c6 (d : Fin 3→R) (a : Fin 10→R) :
    ternaryCubic_c6 (cubicDiagonalCoeffs d a)=(∏ j,d j)^6*ternaryCubic_c6 a := by
  rw [cubicDiagonalCoeffs_formula]
  simp [ternaryCubic_c6,Fin.prod_univ_three]
  ring

variable {F : Type} [Field F]

theorem cubicDiagonal_transform (f : TernaryCubic F) (d : Fin 3→F) :
    (f.transform (Matrix.diagonal d)).coordinates=
      fun i=>(∏ j,d j)⁻¹*cubicDiagonalCoeffs d f.coordinates i := by
  funext i
  change (C (Matrix.diagonal d).det⁻¹*matrixSubstitution (Matrix.diagonal d) f.val).coeff
    (cubicCoefficientMonomial i)=_
  rw [coeff_C_mul,Matrix.det_diagonal,matrixSubstitution_diagonal_coeff]
  have hprod : (∏ j∈(cubicCoefficientMonomial i).support,d j^(cubicCoefficientMonomial i) j)=
      ∏ j,d j^cubicCoefficientExponents i j := by
    change (cubicCoefficientMonomial i).prod (fun j e=>d j^e)=_
    rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
    rfl
  rw [hprod]
  rfl

variable {K : Type} [Field K] [NumberField K]

/-- The actual two integral invariants are preserved by the full
determinant-normalized GL(3) action. Use the chart for transvections
and the explicit balanced weights for diagonal matrices. -/
theorem ternaryCubicTransform_c4c6 (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) (hg : g.det≠0) :
    ternaryCubic_c4 (f.transform g).coordinates=ternaryCubic_c4 f.coordinates ∧
      ternaryCubic_c6 (f.transform g).coordinates=ternaryCubic_c6 f.coordinates := by
  let P (g : Matrix (Fin 3) (Fin 3) F) := ∀ f : TernaryCubic F,
    ternaryCubic_c4 (f.transform g).coordinates=ternaryCubic_c4 f.coordinates ∧
      ternaryCubic_c6 (f.transform g).coordinates=ternaryCubic_c6 f.coordinates
  have hP : P g := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g hg
    · intro d hd f
      rw [Matrix.det_diagonal] at hd
      rw [cubicDiagonal_transform,ternaryCubic_c4_scale,ternaryCubic_c6_scale,cubicDiagonal_c4,cubicDiagonal_c6,
        ←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,inv_mul_cancel₀ hd,one_pow,one_pow,one_mul,one_mul]
      exact ⟨rfl,rfl⟩
    · intro t f
      let j : SLChartIndex 2 := Sum.inl ⟨(t.i,t.j),t.hij⟩
      let u : Fin 8→F := fun l=>if l=cubicChartIndex j then t.c else 0
      have hj : slChart (Finset.univ (α:=SLChartIndex 2)).toList (fun l=>u (cubicChartIndex l))=t.toMatrix := by
        simp only [u,Equiv.apply_eq_iff_eq]
        rw [slChart_at_vector _ (Finset.nodup_toList _) j (Finset.mem_toList.mpr (Finset.mem_univ _))]
        rw [←slChartFactor_linear]
        rfl
      have he : (fun i=>eval u (cubicSLChart f.coordinates i))=(f.transform t.toMatrix).coordinates := by
        funext i
        have h := cubicSLChart_action (RingHom.id F) f.coordinates u i
        rw [MvPolynomial.map_id] at h
        change eval u (cubicSLChart f.coordinates i)=
          ((TernaryCubic.ofCoordinates f.coordinates).transform
            (slChart _ (fun l=>u (cubicChartIndex l)))).coordinates i at h
        rw [TernaryCubic.ofCoordinates_coordinates,hj] at h
        exact h
      have h := cubicSLChart_c4c6_invariant v hInv f.coordinates u
      dsimp only at h
      rwa [he] at h
    · intro g h _ _ hg hh f
      rw [←TernaryCubic.transform_mul]
      exact ⟨(hh (f.transform g)).1.trans (hg f).1,(hh (f.transform g)).2.trans (hg f).2⟩
  exact hP f

theorem ternaryCubicTransform_invariants (v : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic F) (g : Matrix (Fin 3) (Fin 3) F) (hg : g.det≠0) :
    ternaryCubicExplicitInvariantPair.evalA (f.transform g).coordinates=
      ternaryCubicExplicitInvariantPair.evalA f.coordinates ∧
    ternaryCubicExplicitInvariantPair.evalB (f.transform g).coordinates=
      ternaryCubicExplicitInvariantPair.evalB f.coordinates := by
  have he := ternaryCubicTransform_c4c6 v hInv f g hg
  rw [(ternaryCubicExplicitInvariant_eval _).1,(ternaryCubicExplicitInvariant_eval _).1,
    (ternaryCubicExplicitInvariant_eval _).2,(ternaryCubicExplicitInvariant_eval _).2,he.1,he.2]
  exact ⟨rfl,rfl⟩

end SelmerRank
