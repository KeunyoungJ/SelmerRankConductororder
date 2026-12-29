import SelmerRank.FiniteLocalKummer

set_option autoImplicit false
noncomputable section
open NumberField
open scoped Classical

namespace SelmerRank

variable {F : Type} [Field F]

theorem squareClass_eq_one_of_square (u : Fˣ) (r : F) (hr : r^2=(u:F)) :
    squareClass u=1 := by
  have hr₀ : r≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at hr
    exact u.ne_zero hr.symm
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.mk0 r hr₀,?_⟩
  apply Units.ext
  simp only [powMonoidHom_apply,Units.val_pow_eq_pow_val,Units.val_mk0]
  exact hr

theorem squareClass_finite_of_complexEquiv (e : F ≃+* ℂ) : Finite (SquareClasses F) := by
  have h (u : Fˣ) : squareClass u=1 := by
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (e (u:F)) zero_lt_two
    exact squareClass_eq_one_of_square u (e.symm r) (e.injective (by rw [map_pow,e.apply_symm_apply,hr]))
  have : Subsingleton (SquareClasses F) := ⟨fun a b => by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (squares F) a
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (squares F) b
    exact (h u).trans (h v).symm⟩
  infer_instance

theorem squareClass_finite_of_realEquiv (e : F ≃+* ℝ) : Finite (SquareClasses F) := by
  let f : Bool → SquareClasses F := fun b => if b then squareClass (-1:Fˣ) else 1
  apply Finite.of_surjective f
  intro c
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (squares F) c
  by_cases h : 0 ≤ e (u:F)
  · refine ⟨false,?_⟩
    change 1=squareClass u
    exact (squareClass_eq_one_of_square u (e.symm (Real.sqrt (e (u:F))))
      (e.injective (by rw [map_pow,e.apply_symm_apply,Real.sq_sqrt h]))).symm
  · have hpos : 0 ≤ -(e (u:F)) := by linarith
    have he : squareClass (-u)=1 := squareClass_eq_one_of_square (-u)
      (e.symm (Real.sqrt (-(e (u:F))))) (e.injective (by
        rw [map_pow,e.apply_symm_apply,Real.sq_sqrt hpos,Units.val_neg,map_neg]))
    refine ⟨true,?_⟩
    change squareClass (-1:Fˣ)=squareClass u
    have hneg : -u=(-1:Fˣ)*u := by apply Units.ext; simp
    rw [hneg,map_mul] at he
    have hs : squareClass (-1:Fˣ)*squareClass (-1:Fˣ)=1 := by
      rw [← map_mul,neg_mul_neg,one_mul,map_one]
    calc
      _ = squareClass (-1:Fˣ)*1 := (mul_one (squareClass (-1:Fˣ))).symm
      _ = squareClass (-1:Fˣ)*(squareClass (-1:Fˣ)*squareClass u) := by rw [he]
      _ = _ := by
        rw [← mul_assoc (squareClass (-1:Fˣ)) (squareClass (-1:Fˣ)) (squareClass u),hs]
        exact one_mul (squareClass u)

theorem archSquareClasses_finite {K : Type} [Field K] [NumberField K] (v : InfinitePlace K) :
    Finite (SquareClasses v.Completion) := by
  rcases v.isReal_or_isComplex with hr|hc
  · exact squareClass_finite_of_realEquiv (InfinitePlace.Completion.ringEquivRealOfIsReal hr)
  · exact squareClass_finite_of_complexEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)

end SelmerRank
