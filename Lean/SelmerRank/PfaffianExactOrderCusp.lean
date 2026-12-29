import SelmerRank.PfaffianFlexTorsor

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank
variable {K : Type} [Field K] [CharZero K]

/-- The actual coefficients of a level-five nontrivial covering
avoid every forbidden pattern in the cusp table, provided the geometric
covering and hyperplane divisor identifications hold. -/
theorem pfaffian_exactOrder_avoids_patterns (A : AlternatingFive K)
    (hf : PfaffianFiniteHyperplaneIntersections (A.map (algebraMap K (AlgebraicClosure K))))
    (hs : PfaffianTangentRegular (A.map (algebraMap K (AlgebraicClosure K))))
    (hi : PfaffianInfiniteCurve (A.map (algebraMap K (AlgebraicClosure K))))
    (D : PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ)
    (hD : ∀ q∈D.support, q∈projectiveImage (F:=AlgebraicClosure K)
      {t | pfaffianCurvePoint (A.map (algebraMap K (AlgebraicClosure K))) t ∧ t 4=0})
    (hdeg : D.sum (fun _ n=>n)=5)
    {C : Type} (classOf : (PfaffianProjectivePoint (AlgebraicClosure K) →₀ ℕ) → C)
    (W : WeierstrassCurve K) (c : TorsionCocycle W 5)
    (hc : cocycleClass c≠0)
    (e : GeometricTorsion W 5 ≃ PfaffianFlexSet A classOf D)
    (he : ∀ σ P, (e (cocycleAction c σ P)).val=pfaffianGaloisProjectiveMap σ (e P).val)
    (k : Fin 13) : ¬ PfaffianForbiddenPattern A k := by
  intro hp
  by_cases hk : k.val<12
  · let j : Fin 12 := ⟨k.val,hk⟩
    exact pfaffian_forbidden_firstTwelve_baseChange A (algebraMap K _) hf hs j hp
  · have hk' : k=12 := Fin.ext (by omega)
    rw [hk'] at hp
    exact hc (lastPfaffianPattern_cocycle_zero A (lastPfaffianPattern_from_table A hp) hf hi D hD hdeg classOf W c e he)

omit [CharZero K] in
theorem pfaffian_zeroDownset_avoids_table (A : AlternatingFive K)
    (h : ∀ k : Fin 13, ¬ PfaffianForbiddenPattern A k)
    (U : Finset ℕ) (hzero : ∀ n∈U, pfaffianModelCoeff A n=0) :
    ∀ b∈cuspData5.forbidden, ¬b⊆U := by
  intro b hb hsub
  obtain ⟨i,hi,hb'⟩ := List.mem_iff_getElem.mp hb
  have hi' : i<13 := by exact hi
  apply h ⟨i,hi'⟩
  intro n hn
  apply hzero n
  apply hsub
  have he : cuspData5.forbidden[i]?.getD ∅=b := by
    rw [List.getElem?_eq_getElem hi,Option.getD_some,hb']
  exact he ▸ hn

omit [CharZero K] in
theorem pfaffian_zeroDownset_covered (A : AlternatingFive K)
    (h : ∀ k : Fin 13, ¬ PfaffianForbiddenPattern A k)
    (U : Finset ℕ) (hd : cuspData5.DownClosed U) (hzero : ∀ n∈U, pfaffianModelCoeff A n=0) :
    ∃ s∈cuspData5.maxima,U⊆s :=
  cuspCover5 U hd (pfaffian_zeroDownset_avoids_table A h U hzero)

end SelmerRank
