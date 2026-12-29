import SelmerRank.HigherKramerScale

/-! The two point norm quotients have the same cardinality under
both a change of coordinates and a change of quadratic generator. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open WeierstrassCurve
open scoped Classical
namespace SelmerRank.HigherRecord

theorem kramer_quotient_card {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (U : AddSubgroup A) (V : AddSubgroup B)
    (h : ∀ x, e x ∈ V ↔ x ∈ U) : Nat.card (A ⧸ U) = Nat.card (B ⧸ V) := by
  let g := QuotientAddGroup.map U V e.toAddMonoidHom (fun x hx => (h x).mpr hx)
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro x y
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      induction y using QuotientAddGroup.induction_on with
      | _ y =>
        change QuotientAddGroup.mk (e x) = QuotientAddGroup.mk (e y) → _
        rw [QuotientAddGroup.eq_iff_sub_mem,←map_sub,h,QuotientAddGroup.eq_iff_sub_mem]
        exact id
  · intro y
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      refine ⟨QuotientAddGroup.mk (e.symm y),?_⟩
      change QuotientAddGroup.mk (e (e.symm y)) = _
      rw [e.apply_symm_apply]

variable {F : Type} [Field F] [CharZero F] (d e t : Fˣ)
    (h : ∀ z : F, z^2 ≠ d.val) (h' : ∀ z : F, z^2 ≠ e.val)

theorem kramer_norm_card_change (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (quadraticNormQuotient d h (C • W)) = Nat.card (quadraticNormQuotient d h W) := by
  let g := Affine.Point.equivVariableChange W C
  apply kramer_quotient_card g
  intro x
  constructor
  · rintro ⟨Q,hQ⟩
    obtain ⟨P,rfl⟩ := (pointChangeOver W C (QuadraticField d h)).surjective Q
    exact ⟨P,g.injective ((kramer_norm_change W C P).trans hQ)⟩
  · rintro ⟨Q,rfl⟩
    exact ⟨_,(kramer_norm_change W C Q).symm⟩

theorem kramer_norm_card_scale (ht : d = t^2 * e) (W : WeierstrassCurve F) :
    Nat.card (quadraticNormQuotient d h W) = Nat.card (quadraticNormQuotient e h' W) := by
  apply kramer_quotient_card (AddEquiv.refl _)
  intro x
  constructor
  · rintro ⟨Q,rfl⟩
    have he : e = (t⁻¹)^2 * d := by rw [ht,inv_pow,←mul_assoc,inv_mul_cancel,one_mul]
    exact ⟨_,(kramer_field_norm e d t⁻¹ h' h he W Q).symm⟩
  · rintro ⟨Q,rfl⟩
    exact ⟨_,(kramer_field_norm d e t h h' ht W Q).symm⟩

end SelmerRank.HigherRecord

