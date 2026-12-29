import SelmerRank.HigherPfaffianNorm
import SelmerRank.PfaffianProjectiveGeometry

/-! Every nonzero linear form on the standard degree-five section
has only finitely many zeros. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Polynomial Matrix WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherSiegel
variable {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]

omit [W.IsShortNF] [W.IsElliptic] [CharZero F] in
theorem pfaffian_norm_nonzero (l : Fin 5 → F) (hl : l ≠ 0) :
    pfaffianNorm 0 W.a₄ W.a₆ (l 0) (l 1) (l 2) (l 3) (l 4) ≠ 0 := by
  intro h
  obtain ⟨h₀,_,h₂,h₃,h₄,h₅,_⟩ := pfaffian_norm_coeff 0 W.a₄ W.a₆ (l 0) (l 1) (l 2) (l 3) (l 4)
  simp only [h,coeff_zero] at h₀ h₂ h₃ h₄ h₅
  have he₄ : l 4 = 0 := sq_eq_zero_iff.mp (by simpa using h₅.symm)
  have he₃ : l 3 = 0 := sq_eq_zero_iff.mp (by simpa [he₄] using h₄.symm)
  have he₂ : l 2 = 0 := sq_eq_zero_iff.mp (by simpa [he₄,he₃] using h₃.symm)
  have he₁ : l 1 = 0 := sq_eq_zero_iff.mp (by simpa [he₄,he₃,he₂] using h₂.symm)
  have he₀ : l 0 = 0 := sq_eq_zero_iff.mp (by simpa [he₂] using h₀.symm)
  exact hl (funext fun i => by fin_cases i <;> assumption)

omit [CharZero F] in
theorem pfaffian_line_finite [IsAlgClosed F] (l : Fin 5 → F) (hl : l ≠ 0) :
    {P | l ⬝ᵥ pfaffianPoint W P = 0}.Finite := by
  let f := pfaffianNorm 0 W.a₄ W.a₆ (l 0) (l 1) (l 2) (l 3) (l 4)
  choose y hy using fun x => IsAlgClosed.exists_pow_nat_eq (shortRhs W x) (by decide : 0<2)
  have hn (x : F) : W.toAffine.Nonsingular x (y x) := by
    apply W.toAffine.equation_iff_nonsingular.mp
    rw [Affine.equation_iff]
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using hy x
  let Q := fun x => Affine.Point.some x (y x) (hn x)
  let S := (f.roots.toFinset : Set F)
  have hf : S.Finite := Finset.finite_toSet _
  apply (((Set.finite_singleton 0).union (hf.image Q)).union (hf.image (fun x => -Q x))).subset
  intro P h
  change l ⬝ᵥ pfaffianPoint W P = 0 at h
  cases P with
  | zero => exact Or.inl (Or.inl rfl)
  | some x t ht =>
    have hx : x ∈ S := by
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (pfaffian_norm_nonzero W l hl)).mpr
      have he := shortPoint_equation W x t ht
      simp [pfaffianPoint,dotProduct,Fin.sum_univ_five] at h
      simp [IsRoot.def,pfaffianNorm,←show t^2 = x^3+W.a₄*x+W.a₆ from he]
      linear_combination (l 0+l 1*x+l 3*x^2-(l 2+l 4*x)*t)*h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((shortPoint_equation W x t ht).trans (hy x).symm) with e|e
    · exact Or.inl (Or.inr ⟨x,hx,Affine.Point.some.injEq .. |>.mpr ⟨rfl,e.symm⟩⟩)
    · exact Or.inr ⟨x,hx,by dsimp only [Q]; rw [Affine.Point.neg_some,Affine.Point.some.injEq,shortPoint_negY]; exact ⟨rfl,e.symm⟩⟩


omit [CharZero F] in
theorem pfaffian_line_pullback [IsAlgClosed F] (l : (Fin 5 → F) →ₗ[F] F) (hl : l ≠ 0) :
    {P | l (pfaffianPoint W P) = 0}.Finite := by
  let a := fun i : Fin 5 => l (Pi.single i 1)
  have he (x : Fin 5 → F) : l x = a ⬝ᵥ x := by
    have h : x = ∑ i, x i • Pi.single i (1:F) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [h]
    simp [a,map_sum,dotProduct,mul_comm]
  have ha : a ≠ 0 := by
    intro hz
    apply hl
    apply LinearMap.ext
    intro x
    rw [he,hz,zero_dotProduct,LinearMap.zero_apply]
  exact (pfaffian_line_finite W a ha).subset (fun P h => (he _).symm.trans h)

theorem pfaffian_section_hyperplane [IsAlgClosed F] :
    PfaffianFiniteHyperplaneIntersections (pfaffianCoordinateModel (SectionKernel.pfaffianSection W.a₄ W.a₆)) := by
  intro l hl
  let f := fun P => Projectivization.mk F (pfaffianPoint W P) (pfaffian_point_nonzero W P)
  apply ((pfaffian_line_pullback W l hl).image f).subset
  rintro _ ⟨x,hx,⟨hp,he⟩,rfl⟩
  obtain ⟨Q,c,hc,hQ⟩ := pfaffian_point_onto W x hx hp
  refine ⟨Q,?_,?_⟩
  · rw [hQ,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  · exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨c⁻¹,by rw [hQ,inv_smul_smul₀ hc]⟩


theorem pfaffian_section_infinite [IsAlgClosed F] [Infinite F] :
    (projectiveImage (F:=F) {t | pfaffianCurvePoint
      (pfaffianCoordinateModel (SectionKernel.pfaffianSection W.a₄ W.a₆)) t}).Infinite := by
  choose y hy using fun x => IsAlgClosed.exists_pow_nat_eq (shortRhs W x) (by decide : 0<2)
  have hn (x : F) : W.toAffine.Nonsingular x (y x) := by
    apply W.toAffine.equation_iff_nonsingular.mp
    rw [Affine.equation_iff]
    simpa [W.a₁_of_isShortNF,W.a₂_of_isShortNF,W.a₃_of_isShortNF,shortRhs] using hy x
  let Q := fun x => Affine.Point.some x (y x) (hn x)
  let f := fun x => Projectivization.mk F (pfaffianPoint W (Q x)) (pfaffian_point_nonzero W (Q x))
  have hf : Function.Injective f := by
    intro a b h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp h
    exact (Affine.Point.some.injEq .. |>.mp
      (pfaffian_point_eq W (Q a) (Q b) c c.ne_zero hc.symm)).1
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,pfaffian_point_nonzero W (Q x),pfaffian_point_mem W (Q x),rfl⟩

end SelmerRank.HigherSiegel
