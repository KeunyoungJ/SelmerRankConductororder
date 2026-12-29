import SelmerRank.HigherArchEquiv
import SelmerRank.WeilPairArrivals
import SelmerRank.RepresentationCosetProductBound

/-! Coset counting for a fixed finite beta. The shifted coset records
the actual integral arrival, while its equality detects the beta subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {G X ι : Type} [Group G] [MulAction G X]
    {L : ι → Type} [∀ v, Group (L v)] (φ : ∀ v, G →* L v)
    (U : ∀ v, Subgroup (L v)) (β : ∀ v, L v)
    (Γ : Subgroup G) (f₀ : X) (P : X → Prop)

def arrivalCode (q : IntegralOrbitQuotient Γ f₀ P) (v : ι) :
    Quotient (QuotientGroup.rightRel (U v)) :=
  Quotient.mk _ (β v * φ v (integralOrbitRepresentative Γ f₀ P q))

theorem arrival_injective (hΓ : ∀ g : G, (∀ v, β v * φ v g * (β v)⁻¹ ∈ U v) → g ∈ Γ) :
    Function.Injective (arrivalCode φ U β Γ f₀ P) := by
  intro q q' he
  apply integralOrbitRepresentative_eq Γ f₀ P q q'
  apply hΓ
  intro v
  rw [map_mul,map_inv]
  have h := QuotientGroup.rightRel_apply.mp (Quotient.exact (congrFun he v))
  rw [mul_inv_rev,←mul_assoc,mul_assoc (β v)] at h
  exact h

theorem arrival_count (hΓ : ∀ g : G, (∀ v, β v * φ v g * (β v)⁻¹ ∈ U v) → g ∈ Γ)
    (S : Finset ι) (C : ∀ v, Set (Quotient (QuotientGroup.rightRel (U v))))
    (hC : ∀ q v, arrivalCode φ U β Γ f₀ P q v ∈ C v)
    (hfinite : ∀ v : S, Finite (C v.val))
    (houtside : ∀ v ∉ S, (C v).Subsingleton) :
    Finite (IntegralOrbitQuotient Γ f₀ P) ∧
      Nat.card (IntegralOrbitQuotient Γ f₀ P) ≤ ∏ v : S, Nat.card (C v.val) := by
  let f := fun q : IntegralOrbitQuotient Γ f₀ P => fun v : S =>
    (⟨arrivalCode φ U β Γ f₀ P q v.val,hC q v.val⟩ : C v.val)
  have hi : Function.Injective f := by
    intro q q' he
    apply arrival_injective φ U β Γ f₀ P hΓ
    funext v
    by_cases hv : v ∈ S
    · exact congrArg Subtype.val (congrFun he ⟨v,hv⟩)
    · exact houtside v hv (hC q v) (hC q' v)
  let (v : S) := hfinite v
  let : Finite (IntegralOrbitQuotient Γ f₀ P) := Finite.of_injective f hi
  refine ⟨inferInstance,?_⟩
  rw [← Nat.card_pi]
  exact Nat.card_le_card_of_injective f hi


section Product

variable {K : Type} [Field K] [NumberField K]
    {G' X' : Type} [Group G'] [MulAction G' X']
    {L' : FinitePrime K → Type} [∀ v, Group (L' v)]
    (φ' : ∀ v, G' →* L' v) (U' : ∀ v, Subgroup (L' v)) (β' : ∀ v, L' v)
    (Γ' : Subgroup G') (f : X') (P' : X' → Prop)

omit f P' in
theorem arrival_product_bound (M C : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : X') (P' : X' → Prop) (B T : Finset (FinitePrime K)), Disjoint B T →
      ∀ (S : ∀ v, Set (Quotient (QuotientGroup.rightRel (U' v)))) (L₀ Z : ℝ),
      0 ≤ L₀ → primeSetNorm T ≤ Z →
      (∀ v ∈ B ∪ T, Finite (S v)) →
      (Nat.card (∀ v : B, S v.val):ℝ) ≤ L₀^C →
      (∀ v ∈ T, Nat.card (S v) ≤ M) →
      (∀ g : G', (∀ v, β' v * φ' v g * (β' v)⁻¹ ∈ U' v) → g ∈ Γ') →
      (∀ q v, arrivalCode φ' U' β' Γ' f P' q v ∈ S v) →
      (∀ v ∉ B ∪ T, (S v).Subsingleton) →
      Finite (IntegralOrbitQuotient Γ' f P') ∧
        (Nat.card (IntegralOrbitQuotient Γ' f P'):ℝ) ≤ A * L₀^C * Z^ε := by
  obtain ⟨A,hA,h⟩ := representationCosetProduct_bound (K:=K) M C ε he
  refine ⟨A,hA,fun f P' B T hBT S L₀ Z hL hZ hfin hBad hSm hΓ hS hout => ?_⟩
  obtain ⟨h₁,h₂⟩ := arrival_count φ' U' β' Γ' f P' hΓ (B ∪ T) S hS
    (fun v => hfin _ v.property) hout
  rw [←Nat.card_pi] at h₂
  exact ⟨h₁,(Nat.cast_le.mpr h₂).trans (h B T hBT (fun v => S v) L₀ Z hL hZ hfin hBad hSm).2⟩

end Product


section Four
open HigherSiegel WeilPairAdmissible WeilPairCoset WeilPairAction QuadricWeilGroup QuadricWeilLocal QuadricAdelicAction QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

variable {K : Type} [Field K] [NumberField K] (q : QuadricWeilBeta.Class K)
    (x : Fin 20 → K) (P₀ : (Fin 20 → K) → Prop)
    (u : 𝓞 K) (z : Fin 20 → 𝓞 K) (hz : ∀ i, (z i:K) = (u:K) * x i)
    (v : FinitePrime K)
local instance localCharFour : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hz in
theorem arrival_four (r : IntegralOrbitQuotient (rationalFour q) x P₀)
    (R : (Fin 20 → LocalField v) → Prop)
    (hR : R (algebraMap (𝓞 K) (LocalField v) u • ((beta q • model r.out.val) v))) :
    arrivalCode (fun w => liftGroup (algebraMap K (LocalField w))) groupU (fun w => beta q w)
      (rationalFour q) x P₀ r v ∈
      arrivals v (four (LocalField v)) (groupU v)
        ((LocalIntegers v).subtype ∘ (fun i => algebraMap (𝓞 K) (LocalIntegers v) (z i))) R := by
  let g := integralOrbitRepresentative (rationalFour q) x P₀ r
  let a := beta q v * liftGroup (algebraMap K (LocalField v)) g
  refine ⟨a,?_,rfl⟩
  have he : (LocalIntegers v).subtype ∘ (fun i => algebraMap (𝓞 K) (LocalIntegers v) (z i)) =
      algebraMap (𝓞 K) (LocalField v) u • model x v := by
    funext j
    change algebraMap (𝓞 K) (LocalField v) (z j) = _ * algebraMap K (LocalField v) (x j)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v),show algebraMap (𝓞 K) K (z j) = algebraMap (𝓞 K) K u * x j from hz j,map_mul,
      IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v)]
  rw [he]
  change R (a • (algebraMap (𝓞 K) (LocalField v) u • model x v))
  have hs : a • (algebraMap (𝓞 K) (LocalField v) u • model x v) =
      algebraMap (𝓞 K) (LocalField v) u • (a • model x v) := by
    change (four (LocalField v)).act a _ = _ • (four (LocalField v)).act a _
    rw [←HigherWeilRepresentation.four_act,←HigherWeilRepresentation.four_act, Matrix.mulVec_smul]
  rw [hs]
  change R (algebraMap (𝓞 K) (LocalField v) u • ((beta q v * phi K g v) • model x v))
  rw [mul_smul,←show model (g • x) v = phi K g v • model x v from congrFun (model_smul g x) v,
    show g • x = r.out.val from integralOrbitRepresentative_spec _ _ _ _]
  exact hR

end Four

section Five
open HigherSiegel WeilPairAdmissible WeilPairCoset WeilPairAction PfaffianWeilGroup PfaffianWeilLocal PfaffianAdelicAction PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

variable {K : Type} [Field K] [NumberField K] (q : PfaffianWeilBeta.Class K)
    (x : Fin 50 → K) (P₀ : (Fin 50 → K) → Prop)
    (u : 𝓞 K) (z : Fin 50 → 𝓞 K) (hz : ∀ i, (z i:K) = (u:K) * x i)
    (v : FinitePrime K)
local instance localCharFive : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

include hz in
theorem arrival_five (r : IntegralOrbitQuotient (rationalFive q) x P₀)
    (R : (Fin 50 → LocalField v) → Prop)
    (hR : R (algebraMap (𝓞 K) (LocalField v) u • ((beta q • model r.out.val) v))) :
    arrivalCode (fun w => liftGroup (algebraMap K (LocalField w))) groupU (fun w => beta q w)
      (rationalFive q) x P₀ r v ∈
      arrivals v (five (LocalField v)) (groupU v)
        ((LocalIntegers v).subtype ∘ (fun i => algebraMap (𝓞 K) (LocalIntegers v) (z i))) R := by
  let g := integralOrbitRepresentative (rationalFive q) x P₀ r
  let a := beta q v * liftGroup (algebraMap K (LocalField v)) g
  refine ⟨a,?_,rfl⟩
  have he : (LocalIntegers v).subtype ∘ (fun i => algebraMap (𝓞 K) (LocalIntegers v) (z i)) =
      algebraMap (𝓞 K) (LocalField v) u • model x v := by
    funext j
    change algebraMap (𝓞 K) (LocalField v) (z j) = _ * algebraMap K (LocalField v) (x j)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v),show algebraMap (𝓞 K) K (z j) = algebraMap (𝓞 K) K u * x j from hz j,map_mul,
      IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v)]
  rw [he]
  change R (a • (algebraMap (𝓞 K) (LocalField v) u • model x v))
  have hs : a • (algebraMap (𝓞 K) (LocalField v) u • model x v) =
      algebraMap (𝓞 K) (LocalField v) u • (a • model x v) := by
    change (five (LocalField v)).act a _ = _ • (five (LocalField v)).act a _
    rw [←HigherWeilRepresentation.five_act,←HigherWeilRepresentation.five_act, Matrix.mulVec_smul]
  rw [hs]
  change R (algebraMap (𝓞 K) (LocalField v) u • ((beta q v * phi K g v) • model x v))
  rw [mul_smul,←show model (g • x) v = phi K g v • model x v from congrFun (model_smul g x) v,
    show g • x = r.out.val from integralOrbitRepresentative_spec _ _ _ _]
  exact hR

end Five

end SelmerRank.HigherRecord
