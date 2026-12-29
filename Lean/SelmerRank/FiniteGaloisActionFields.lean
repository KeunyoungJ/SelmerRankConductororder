import SelmerRank.CocycleFields

set_option autoImplicit false
noncomputable section
open scoped Classical Topology

namespace SelmerRank
variable {K G : Type} [Field K] [Group G]

abbrev FiniteGaloisAction (K G : Type) [Field K] [Group G] :=
  {ρ : GaloisAut K →* G // IsLocallyConstant ρ}

def FiniteGaloisAction.closedKernel (ρ : FiniteGaloisAction K G) : ClosedSubgroup (GaloisAut K) :=
  ⟨ρ.val.ker,ρ.val.ker.isClosed_of_isOpen (ρ.property.isOpen_fiber 1)⟩

def FiniteGaloisAction.field (ρ : FiniteGaloisAction K G) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField ρ.val.ker

variable [CharZero K]

theorem FiniteGaloisAction.fixingSubgroup (ρ : FiniteGaloisAction K G) :
    ρ.field.fixingSubgroup=ρ.val.ker :=
  InfiniteGalois.fixingSubgroup_fixedField ρ.closedKernel

theorem FiniteGaloisAction.finite_galois (ρ : FiniteGaloisAction K G) :
    FiniteDimensional K ρ.field ∧ IsGalois K ρ.field := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
  rw [ρ.fixingSubgroup]
  exact ⟨ρ.property.isOpen_fiber 1,inferInstance⟩

variable [Finite G]

theorem FiniteGaloisAction.degree_le (ρ : FiniteGaloisAction K G) :
    Module.finrank K ρ.field≤Nat.card G := by
  obtain ⟨hf,hg⟩ := ρ.finite_galois
  let H := ρ.closedKernel
  let : H.Normal := by change ρ.val.ker.Normal; infer_instance
  have e := InfiniteGalois.normalAutEquivQuotient H
  rw [← IsGalois.card_aut_eq_finrank]
  have hc : Nat.card (GaloisAut K ⧸ ρ.val.ker)=Nat.card (ρ.field ≃ₐ[K] ρ.field) := Nat.card_congr e.toEquiv
  rw [← hc]
  change Nat.card (GaloisAut K ⧸ ρ.val.ker)≤_
  rw [← Subgroup.index_eq_card,Subgroup.index_ker]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

abbrev FiniteGaloisActionFiber (K G : Type) [Field K] [Group G]
    (L : IntermediateField K (AlgebraicClosure K)) :=
  {ρ : FiniteGaloisAction K G // ρ.field=L}

theorem finiteGaloisActionFiber_bound (L : IntermediateField K (AlgebraicClosure K)) :
    Finite (FiniteGaloisActionFiber K G L) ∧
      Nat.card (FiniteGaloisActionFiber K G L)≤(Nat.card G)^(Nat.card G) := by
  by_cases h : Nonempty (FiniteGaloisActionFiber K G L)
  · let ρ₀ := h.some
    let H := ρ₀.val.val.ker
    let Q := GaloisAut K ⧸ H
    have hker (ρ : FiniteGaloisActionFiber K G L) : H=ρ.val.val.ker := by
      rw [← ρ.val.fixingSubgroup,ρ.property,← ρ₀.property,ρ₀.val.fixingSubgroup]
    let encode (ρ : FiniteGaloisActionFiber K G L) : Q→G :=
      QuotientGroup.lift H ρ.val.val (hker ρ).le
    have hi : Function.Injective encode := by
      intro ρ τ he
      apply Subtype.ext
      apply Subtype.ext
      ext σ : 1
      exact congrFun he (QuotientGroup.mk' H σ)
    let e := QuotientGroup.quotientKerEquivRange ρ₀.val.val
    let : Finite Q := Finite.of_equiv _ e.symm.toEquiv
    have hQ : Nat.card Q≤Nat.card G :=
      (Nat.card_congr e.toEquiv).le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    refine ⟨Finite.of_injective encode hi,?_⟩
    have hc := Nat.card_le_card_of_injective encode hi
    rw [Nat.card_fun] at hc
    exact hc.trans (Nat.pow_le_pow_right Nat.card_pos hQ)
  · let : IsEmpty (FiniteGaloisActionFiber K G L) := not_nonempty_iff.mp h
    exact ⟨inferInstance,by simp⟩

def finiteGaloisActionFiberCode (L : IntermediateField K (AlgebraicClosure K)) :
    FiniteGaloisActionFiber K G L ↪ Fin ((Nat.card G)^(Nat.card G)) := by
  obtain ⟨hf,hc⟩ := finiteGaloisActionFiber_bound (G:=G) L
  let := hf
  exact (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

variable [NumberField K]

def FiniteGaloisAction.absoluteField (ρ : FiniteGaloisAction K G) : AbsoluteSubfield := by
  let : FiniteDimensional K ρ.field := ρ.finite_galois.1
  let : FiniteDimensional ℚ ρ.field := FiniteDimensional.trans ℚ K _
  let L := ρ.field.restrictScalars ℚ
  let : FiniteDimensional ℚ L := ‹FiniteDimensional ℚ ρ.field›
  exact ⟨L.map (absoluteEmbedding K),LinearEquiv.finiteDimensional (L.equivMap (absoluteEmbedding K)).toLinearEquiv⟩

omit [Finite G] in
theorem FiniteGaloisAction.absoluteField_degree (ρ : FiniteGaloisAction K G) :
    fieldDegree ρ.absoluteField=Module.finrank ℚ K*Module.finrank K ρ.field := by
  let : FiniteDimensional K ρ.field := ρ.finite_galois.1
  let : FiniteDimensional ℚ ρ.field := FiniteDimensional.trans ℚ K _
  change Module.finrank ℚ ((ρ.field.restrictScalars ℚ).map (absoluteEmbedding K))=_
  exact ((ρ.field.restrictScalars ℚ).equivMap (absoluteEmbedding K)).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_mul_finrank ℚ K ρ.field).symm

omit [Finite G] in
theorem FiniteGaloisAction.field_eq_of_absolute_eq {ρ τ : FiniteGaloisAction K G}
    (h : ρ.absoluteField=τ.absoluteField) : ρ.field=τ.field := by
  apply IntermediateField.restrictScalars_injective ℚ
  apply IntermediateField.map_injective (absoluteEmbedding K)
  exact congrArg Subtype.val h

/-- Count any injectively encoded family of finite Galois actions through
the permitted field count, with a uniform target-size bound. -/
theorem finiteGaloisAction_code {α : Type} (ρ : α→FiniteGaloisAction K G) (hρ : Function.Injective ρ)
    (M B : ℕ) (hB : Nat.card G≤B)
    (hRam : ∀ a, supportedDiscriminant M (ρ a).absoluteField) :
    ∃ encode : α→boundedSupport (Module.finrank ℚ K*B) M × Fin (B^B), Function.Injective encode := by
  have hcard : (Nat.card G)^(Nat.card G)≤B^B :=
    (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (Nat.card_pos.trans_le hB) hB)
  let field (a : α) : boundedSupport (Module.finrank ℚ K*B) M :=
    ⟨(ρ a).absoluteField,by
      refine ⟨?_,hRam a⟩
      rw [FiniteGaloisAction.absoluteField_degree]
      exact Nat.mul_le_mul_left _ ((ρ a).degree_le.trans hB)⟩
  let code (a : α) := Fin.castLE hcard (finiteGaloisActionFiberCode (G:=G) (ρ a).field ⟨ρ a,rfl⟩)
  refine ⟨fun a=>(field a,code a),?_⟩
  intro a b he
  have hF := FiniteGaloisAction.field_eq_of_absolute_eq (ρ:=ρ a) (τ:=ρ b)
    (congrArg Subtype.val (congrArg Prod.fst he))
  have hC := Fin.castLE_injective hcard (congrArg Prod.snd he)
  apply hρ
  have hs : (⟨ρ a,rfl⟩ : FiniteGaloisActionFiber K G (ρ a).field)=⟨ρ b,hF.symm⟩ := by
    apply (finiteGaloisActionFiberCode (ρ a).field).injective
    exact hC.trans (by generalize (ρ a).field=L at hF ⊢; cases hF; rfl)
  exact congrArg Subtype.val hs

end SelmerRank
