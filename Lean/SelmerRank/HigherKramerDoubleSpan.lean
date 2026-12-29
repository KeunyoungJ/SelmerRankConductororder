import SelmerRank.HigherKramerCompletionCard
import SelmerRank.HigherKramerNormUpper
import SelmerRank.HigherKramerTwistDimension

/-! Two independent classes with divisible norm exhaust the doubling
quotient over a quadratic field, forcing the norm image to be the doubling subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local instance kramerDoubleSpanChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_double_span (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (h : ∀ z : F, z^2 ≠ (finiteUnitsMap v d).val)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (P Q : (W⁄(QuadraticField (finiteUnitsMap v d) h)).toAffine.Point)
    (hp : ∀ X, 2 • X ≠ P) (hq : ∀ X, 2 • X ≠ Q) (hr : ∀ X, 2 • X ≠ P+Q)
    (hp' : ∃ B, ellipticNorm W P = 2 • B) (hq' : ∃ B, ellipticNorm W Q = 2 • B)
    (hw : Nat.card {X : W.toAffine.Point // 2 • X = 0} = 2) :
    quadraticNormDimension (finiteUnitsMap v d) h W = 1 := by
  let a := finiteUnitsMap v d
  let L := QuadraticField a h
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let M := (W⁄L).toAffine.Point
  let U := (nsmulAddMonoidHom (α:=M) 2).range
  let i := QuotientAddGroup.mk' U
  have h₁ : i (P) ≠ 0 := by
    intro he
    obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact hp X hX
  have h₂ : i (Q) ≠ 0 := by
    intro he
    obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact hq X hX
  have h₃ : i (P)+i (Q) ≠ 0 := by
    rw [←map_add]
    intro he
    obtain ⟨X,hX⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    exact hr X hX
  have he : i (P) ≠ i (Q) := by
    intro e
    apply h₃
    rw [e,←map_add,←two_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Q,rfl⟩
  let f : Fin 4 → M ⧸ U := ![0,i P,i Q,i (P+Q)]
  have hi : Function.Injective f := by
    intro x y hxy
    rw [show f = ![0,i P,i Q,i P+i Q] by simp [f,map_add]] at hxy
    fin_cases x <;> fin_cases y <;> simp [Fin.isValue] at hxy ⊢
    all_goals first | exact (h₁ hxy).elim | exact (h₁ hxy.symm).elim | exact (h₂ hxy).elim |
      exact (h₂ hxy.symm).elim | exact (h₃ hxy).elim | exact (h₃ hxy.symm).elim |
      exact (he hxy).elim | exact (he hxy.symm).elim
  have hm : Nat.card (M ⧸ U) ≤ 4 := (kramer_completion_card v hv d h W).trans_le (twoTorsion_card_le _)
  let : Finite {P : M // 2 • P = 0} := twoTorsion_finite _
  let : Nonempty {P : M // 2 • P = 0} := ⟨⟨0,nsmul_zero _⟩⟩
  let : Finite (M ⧸ U) := Nat.finite_of_card_ne_zero ((kramer_completion_card v hv d h W).trans_ne Nat.card_pos.ne')
  have hs : Function.Surjective f := by
    have h' := Nat.card_le_card_of_injective f hi
    rw [Nat.card_fin] at h'
    exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,by rw [Nat.card_fin]; exact le_antisymm h' hm⟩).2
  have hN (X : M) : ∃ B, ellipticNorm W X = 2 • B := by
    obtain ⟨n,hn⟩ := hs (i X)
    have hB : ∃ Y : M, i Y = i X ∧ ∃ B, ellipticNorm W Y = 2 • B := by
      fin_cases n
      · exact ⟨0,by rw [map_zero]; exact hn,0,by rw [map_zero,nsmul_zero]⟩
      · exact ⟨P,hn,hp'⟩
      · exact ⟨Q,hn,hq'⟩
      · obtain ⟨B,hB⟩ := hp'
        obtain ⟨C,hC⟩ := hq'
        exact ⟨P+Q,hn,B+C,by rw [map_add,hB,hC,smul_add]⟩
    obtain ⟨Y,hY,B,hB⟩ := hB
    obtain ⟨Z,hZ⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hY
    refine ⟨B-ellipticNorm W Z,?_⟩
    rw [smul_sub,←map_nsmul,show 2 • Z = Y-X from hZ,map_sub,hB]
    abel
  obtain ⟨_,hc⟩ := mattuck_division_card v (mattuck_direct K) W 2 (by decide)
  rw [Nat.cast_ofNat,local_order_two_eq_zero v hv,pow_zero,mul_one,hw] at hc
  exact quadratic_dimension_of_card a h W 1 ((kramer_double_card v a h W hN).trans hc)

end SelmerRank.HigherRecord

