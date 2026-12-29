import SelmerRank.PfaffianChartLinear

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Matrix MvPolynomial
open scoped Classical BigOperators

namespace SelmerRank
theorem pfaffianActionChart_det {k : Type} [Field k] (h₂ : (2:k)≠0) (t : Fin 48→k) :
    (pfaffianActionMatrix
      (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inl j))))
      (slChart (Finset.univ (α:=SLChartIndex 4)).toList (fun j=>t (pfaffianChartIndex (Sum.inr j))))).det=1 := by
  let R₀ := MvPolynomial (Fin 48) k
  let F := FractionRing R₀
  let φ : R₀→+*F := algebraMap R₀ F
  let g : Matrix (Fin 5) (Fin 5) R₀ := slChart (Finset.univ (α:=SLChartIndex 4)).toList
    (fun j=>X (pfaffianChartIndex (Sum.inl j)))
  let h : Matrix (Fin 5) (Fin 5) R₀ := slChart (Finset.univ (α:=SLChartIndex 4)).toList
    (fun j=>X (pfaffianChartIndex (Sum.inr j)))
  let A := pfaffianActionMatrix g h
  let B := pfaffianActionMatrix (adjugate g) (adjugate h)
  have hg : g.det=1 := slChart_det _ _
  have hh : h.det=1 := slChart_det _ _
  have h₂F : (2:F)≠0 := by
    have he : (algebraMap k F) 2≠0 := (map_ne_zero (algebraMap k F)).mpr h₂
    simpa only [map_ofNat] using he
  have hAB : A*B=1 := by
    apply Matrix.ext
    intro i j
    apply IsFractionRing.injective R₀ F
    change ((A*B).map φ) i j=(Matrix.map (1 : Matrix (Fin 50) (Fin 50) R₀) φ) i j
    rw [Matrix.map_mul,Matrix.map_one _ (map_zero φ) (map_one φ)]
    change ((pfaffianActionMatrix g h).map φ*(pfaffianActionMatrix (adjugate g) (adjugate h)).map φ) i j=_
    rw [pfaffianActionMatrix_map,pfaffianActionMatrix_map,pfaffianActionMatrix_mul_field h₂F,
      ←Matrix.map_mul,←Matrix.map_mul,adjugate_mul,adjugate_mul,hg,hh,one_smul,
      Matrix.map_one _ (map_zero φ) (map_one φ),pfaffianActionMatrix_one_field]
  have hg0 : g.map (eval 0)=1 := by
    unfold g
    rw [slChart_map]
    have he : (fun j : SLChartIndex 4=>eval 0 (X (pfaffianChartIndex (Sum.inl j)) : R₀))=fun _=>0 := by
      funext j
      exact eval_X _
    rw [he,slChart_zero]
  have hh0 : h.map (eval 0)=1 := by
    unfold h
    rw [slChart_map]
    have he : (fun j : SLChartIndex 4=>eval 0 (X (pfaffianChartIndex (Sum.inr j)) : R₀))=fun _=>0 := by
      funext j
      exact eval_X _
    rw [he,slChart_zero]
  have hA : A.map (eval 0)=1 := by
    change (pfaffianActionMatrix g h).map (eval 0)=1
    rw [pfaffianActionMatrix_map,hg0,hh0,pfaffianActionMatrix_one_field]
  have hd := polynomialMatrix_det_one A B hAB hA
  have he := congrArg (eval t) hd
  rw [RingHom.map_det,map_one] at he
  change (A.map (eval t)).det=1 at he
  dsimp [A] at he
  rw [pfaffianActionMatrix_map] at he
  unfold g h at he
  rw [slChart_map,slChart_map] at he
  have ht₁ : (fun j : SLChartIndex 4=>eval t (X (pfaffianChartIndex (Sum.inl j)) : R₀))=
      fun j=>t (pfaffianChartIndex (Sum.inl j)) := funext fun _=>eval_X _
  have ht₂ : (fun j : SLChartIndex 4=>eval t (X (pfaffianChartIndex (Sum.inr j)) : R₀))=
      fun j=>t (pfaffianChartIndex (Sum.inr j)) := funext fun _=>eval_X _
  rw [ht₁,ht₂] at he
  exact he

end SelmerRank
