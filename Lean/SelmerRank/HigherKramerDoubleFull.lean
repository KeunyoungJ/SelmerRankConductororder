import SelmerRank.HigherKramerCompletionCard
import SelmerRank.HigherKramerNormUpper
import SelmerRank.HigherKramerTwistDimension

/-! Two independent classes coming from the base field exhaust
the doubling quotient over the extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerDoubleFullChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_double_full (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsElliptic] (P Q : W.toAffine.Point)
    (hp : ∀ X, 2 • X ≠ finiteExtensionPointMap (L:=QuadraticField (finiteUnitsMap v d) h) W P)
    (hq : ∀ X, 2 • X ≠ finiteExtensionPointMap (L:=QuadraticField (finiteUnitsMap v d) h) W Q)
    (hr : ∀ X, 2 • X ≠ finiteExtensionPointMap (L:=QuadraticField (finiteUnitsMap v d) h) W (P+Q)) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 2 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let M := (W⁄L).toAffine.Point
  let U := (nsmulAddMonoidHom (α:=M) 2).range
  let V := (nsmulAddMonoidHom (α:=W.toAffine.Point) 2).range
  let j := finiteExtensionPointMap (L:=L) W
  let g := QuotientAddGroup.map V U j (fun _ h' => by
    obtain ⟨t,rfl⟩ := h'
    exact ⟨j t,by change 2 • j t = j (2 • t); rw [map_nsmul]⟩)
  let i := QuotientAddGroup.mk' U
  let k := QuotientAddGroup.mk' V
  have h₁ : i (j P) ≠ 0 := by
    intro he
    obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact hp X hX
  have h₂ : i (j Q) ≠ 0 := by
    intro he
    obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact hq X hX
  have h₃ : i (j P)+i (j Q) ≠ 0 := by
    rw [←map_add,←map_add]
    intro he
    obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact hr X hX
  have he : i (j P) ≠ i (j Q) := by
    intro e
    apply h₃
    rw [e,←map_add,←two_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨j Q,rfl⟩
  let f : Fin 4 → W.toAffine.Point ⧸ V := ![0,k P,k Q,k (P+Q)]
  have hi : Function.Injective (g ∘ f) := by
    intro x y hxy
    have hg : g ∘ f = ![0,i (j P),i (j Q),i (j P)+i (j Q)] := by
      funext x
      fin_cases x
      · exact map_zero g
      · rfl
      · rfl
      · change i (j (P+Q)) = _
        rw [map_add,map_add]
        rfl
    rw [hg] at hxy
    fin_cases x <;> fin_cases y <;> simp [Fin.isValue] at hxy ⊢
    all_goals first | exact (h₁ hxy).elim | exact (h₁ hxy.symm).elim | exact (h₂ hxy).elim |
      exact (h₂ hxy.symm).elim | exact (h₃ hxy).elim | exact (h₃ hxy.symm).elim |
      exact (he hxy).elim | exact (he hxy.symm).elim
  obtain ⟨hf,hc⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  let : Finite (W.toAffine.Point ⧸ V) := hf
  rw [Nat.cast_ofNat,local_order_two_eq_zero v hv,pow_zero,mul_one] at hc
  have hw : Nat.card (W.toAffine.Point ⧸ V) = 4 := by
    have h' := Nat.card_le_card_of_injective f (Function.Injective.of_comp hi)
    rw [Nat.card_fin] at h'
    exact le_antisymm (hc.trans_le (twoTorsion_card_le W)) h'
  have hm : Nat.card (M ⧸ U) ≤ 4 := (kramer_completion_card v hv d h W).trans_le (twoTorsion_card_le _)
  let : Finite {P : M // 2 • P = 0} := twoTorsion_finite _
  let : Nonempty {P : M // 2 • P = 0} := ⟨⟨0,nsmul_zero _⟩⟩
  let : Finite (M ⧸ U) := Nat.finite_of_card_ne_zero ((kramer_completion_card v hv d h W).trans_ne Nat.card_pos.ne')
  have hs : Function.Surjective g := by
    have h' : Nat.card (Fin 4) = Nat.card (M ⧸ U) := by
      rw [Nat.card_fin]
      have h₄ := Nat.card_le_card_of_injective (g ∘ f) hi
      rw [Nat.card_fin] at h₄
      exact le_antisymm h₄ hm
    exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,h'⟩).2.of_comp
  have hN (X : M) : ∃ B, ellipticNorm W X = 2 • B := by
    obtain ⟨B,hB⟩ := hs (i X)
    induction B using QuotientAddGroup.induction_on with
    | _ B =>
      change QuotientAddGroup.mk (j B) = QuotientAddGroup.mk X at hB
      obtain ⟨Y,hY⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hB
      refine ⟨B-ellipticNorm W Y,?_⟩
      rw [smul_sub,←map_nsmul,show 2 • Y = _ from hY,map_sub,
        show ellipticNorm W (j B) = 2 • B by unfold j; rw [ellipticNorm_of_base,quadraticField_finrank]]
      abel
  exact quadratic_dimension_of_card a h W 2 ((kramer_double_card v a h W hN).trans hw)

end SelmerRank.HigherRecord

