import SelmerRank.HigherFiberClearing

/-! Split the possible shifted local arrivals into the bad ideal,
smooth discriminant reduction and unit discriminant. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel WeilPairCoset WeilPairAdmissible HomogeneousDiscriminant

variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e)

theorem smooth_target (z : Fin (n+1) → 𝓞 K) (v : FinitePrime K)
    (hv : v ∈ coeffSupport (algebraMap (𝓞 K) K (D.eval z)))
    (hb : v ∉ idealPrimeSupport (D.badIdeal z)) :
    D.eval (IsLocalRing.residue (LocalIntegers v) ∘ (diagonalVector z v)) = 0 ∧
      ¬ D.singular (IsLocalRing.residue (LocalIntegers v) ∘ (diagonalVector z v)) := by
  rw [show IsLocalRing.residue (LocalIntegers v) ∘ diagonalVector z v =
    (fun i => residueMap v (z i)) from funext fun i => (residueMap_eq_local v (z i)).symm]
  exact bad_smooth (D:=D) z v hv hb

theorem unit_target (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0) (v : FinitePrime K)
    (hv : v ∉ coeffSupport (algebraMap (𝓞 K) K (D.eval z))) :
    localNatOrder v (D.eval (diagonalVector z v)) = 0 := by
  rw [D.diagonalVector_order z hz v,not_not.mp (fun h => hv ((mem_coeffSupport _ _).mpr h))]
  rfl

theorem arrival_cover {G' X' : Type} [Group G'] [MulAction G' X']
    {L' : FinitePrime K → Type} [∀ v, Group (L' v)]
    (φ : ∀ v, G' →* L' v) (U : ∀ v, Subgroup (L' v)) (β : ∀ v, L' v)
    (Γ : Subgroup G') (hΓ : ∀ g, (∀ v, β v * φ v g * (β v)⁻¹ ∈ U v) → g ∈ Γ)
    (M C : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : X') (P : X' → Prop) (B H : Finset (FinitePrime K))
      (L₀ Z : ℝ), 0 ≤ L₀ → B ⊆ H → primeSetNorm H ≤ Z →
      ∀ (S T : ∀ v, Set (Coset (U v))),
      (∀ v, Finite (S v)) → (∀ v ∉ H, Nat.card (S v) = 1) →
      (Nat.card (∀ v : B, S v.val):ℝ) ≤ L₀^C →
      (∀ v ∈ H \ B, Finite (T v) ∧ Nat.card (T v) ≤ M) →
      (∀ q v, arrivalCode φ U β Γ f P q v ∈ S v) →
      (∀ q v, v ∈ H \ B → arrivalCode φ U β Γ f P q v ∈ T v) →
      Finite (IntegralOrbitQuotient Γ f P) ∧
        (Nat.card (IntegralOrbitQuotient Γ f P):ℝ) ≤ A * L₀^C * Z^ε := by
  obtain ⟨A,hA,h⟩ := arrival_product_bound (X':=X') φ U β Γ M C ε he
  refine ⟨A,hA,fun f P B H L₀ Z hL hBH hZ S T hS h₁ hB hT ha hb => ?_⟩
  let R := fun v => if v ∈ H \ B then T v else S v
  have hN : primeSetNorm (H \ B) ≤ Z := by
    refine le_trans ?_ hZ
    unfold primeSetNorm
    exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset (fun v _ => (primeNorm_pos v).le) (fun v _ _ => primeNorm_one_le v)
  refine h f P B (H \ B) Finset.disjoint_sdiff R L₀ Z hL hN ?_ ?_ ?_ hΓ ?_ ?_
  · intro v _
    by_cases hv : v ∈ H \ B
    · rw [show R v = T v from ite_eq_left hv]
      exact (hT v hv).1
    · rw [show R v = S v from ite_eq_right hv]
      exact hS v
  · have hR : ∀ v : B, R v.val = S v.val := fun v => ite_eq_right
      (fun hv => (Finset.mem_sdiff.mp hv).2 v.property)
    rw [Nat.card_congr (Equiv.piCongrRight (fun v => WeilPairCoset.setEquiv (hR v)))]
    exact hB
  · intro v hv
    rw [show R v = T v from ite_eq_left hv]
    exact (hT v hv).2
  · intro q v
    by_cases hv : v ∈ H \ B
    · rw [show R v = T v from ite_eq_left hv]
      exact hb q v hv
    · rw [show R v = S v from ite_eq_right hv]
      exact ha q v
  · intro v hv
    have h₀ : v ∉ H := fun h₀ => hv (by
      by_cases he : v ∈ B
      · exact Finset.mem_union_left _ he
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h₀,he⟩))
    rw [show R v = S v from ite_eq_right (fun h => h₀ (Finset.mem_sdiff.mp h).1)]
    let := hS v
    have he : Subsingleton (S v) := (Nat.card_eq_one_iff_unique.mp (h₁ v h₀)).1
    exact fun x hx y hy => congrArg Subtype.val (he.elim ⟨x,hx⟩ ⟨y,hy⟩)


section Four
open QuadricWeilGroup QuadricWeilLocal QuadricAdelicAction QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

theorem cosets_four :
    ∃ C N : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ q : QuadricWeilBeta.Class K,
      ∃ A : ℝ, 0 < A ∧ ∀ (x : Fin 20 → K) (P : (Fin 20 → K) → Prop)
        (u : 𝓞 K) (z : Fin 20 → 𝓞 K), quadricDeltaStarData.eval z ≠ 0 →
        (∀ i, (z i:K) = (u:K)*x i) →
        ∀ Z : ℝ, orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (quadricDeltaStarData.eval z))) ≤ Z →
        (∀ v ∉ idealPrimeSupport (quadricDeltaStarData.badIdeal z), (24:LocalResidue v) ≠ 0 ∧ (331776:LocalResidue v) ≠ 0 ∧ (191102976:LocalResidue v) ≠ 0 ∧ N < Nat.card (LocalResidue v)) →
        (∀ v ∉ idealPrimeSupport (quadricDeltaStarData.badIdeal z), beta q v = 1) →
        (∀ y, P y → integralFour q y) →
        (∀ y, P y → ∃ z' : Fin 20 → 𝓞 K, (∀ i, (z' i:K) = (u:K)*y i) ∧
          quadricDeltaStarData.eval z' = quadricDeltaStarData.eval z ∧ quadricDeltaStarData.badIdeal z' = quadricDeltaStarData.badIdeal z) →
        Finite (IntegralOrbitQuotient (rationalFour q) x P) ∧
          (Nat.card (IntegralOrbitQuotient (rationalFour q) x P):ℝ) ≤
            A * ((quadricDeltaStarData.badIdeal z).val.absNorm:ℝ)^C * Z^ε := by
  obtain ⟨C,hC,hB⟩ := QuadricTorus.quadricBadCosetProduct_bound_actual  (K:=K)
  obtain ⟨M,N,hM⟩ := smoothFour_bound (K:=K)
  obtain ⟨C₀,_,h₀⟩ := allFour_bound (K:=K)
  refine ⟨C,N,hC,fun ε he q => ?_⟩
  obtain ⟨A,hA,h⟩ := arrival_cover (X':=Fin 20 → K) (fun v => liftGroup (algebraMap K (LocalField v)))
    groupU (fun v => beta q v) (rationalFour q) (fun _ hg => hg) M C ε he
  refine ⟨A,hA,fun x P u z hz hz' Z hZ hE hβ hI hP => ?_⟩
  let B := idealPrimeSupport (quadricDeltaStarData.badIdeal z)
  let H := coeffSupport (algebraMap (𝓞 K) K (quadricDeltaStarData.eval z))
  let a := diagonalVector z
  have hd (v : FinitePrime K) : integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) (a v) ≠ 0 := by
    have hn := quadricDeltaStarData.diagonalVector_eval_ne z hz v
    rw [quadricDeltaStarData_eval,←quadricIntegralPolynomialValue_eq_disc] at hn
    exact (mul_ne_zero_iff.mp hn).2
  refine h x P B H _ Z (Nat.cast_nonneg _) (bad_support (D:=quadricDeltaStarData) z)
    ((support_norm (quadricDeltaStarData.eval z)).trans hZ) (fun v => allFour v (a v))
    (fun v => smoothFour v (a v)) (fun v => (h₀ v _ (hd v)).1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    apply allFour_one v  _ (hd v)
    have ho := unit_target quadricDeltaStarData z hz v hv
    have hne := quadricDeltaStarData.diagonalVector_eval_ne z hz v
    rw [quadricDeltaStarData_eval,←quadricIntegralPolynomialValue_eq_disc] at hne ho
    rw [localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp hne).1 (hd v)] at ho
    change localNatOrder v (integralPolynomialValue v (quadricDiscriminantPolynomial ℤ) (a v)) = 0
    omega
  · rw [Nat.card_congr (Equiv.piCongrRight (fun v : B => allFourEquiv v.val (a v.val)))]
    exact (hB z hz).2
  · intro v hv
    obtain ⟨_,hb⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hE v hb
    exact hM v h₁ h₂ h₃ h₄ _ (hd v)
  · intro r v
    refine arrival_four q x P u z hz' v r (localVectorIntegral v) (fun i => ?_)
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le (hI _ r.out.property.2 v i)).trans
      (show localValuation v (algebraMap (𝓞 K) (LocalField v) u) ≤ 1 from
        (algebraMap (𝓞 K) (LocalIntegers v) u).property)
  · intro r v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨z',he₁,he₂,he₃⟩ := hP _ r.out.property.2
    refine arrival_four q x P u z hz' v r (goodFour v ) ?_
    have hs := smooth_target quadricDeltaStarData z' v (by rw [he₂]; exact h₁) (by rw [he₃]; exact h₂)
    refine ⟨diagonalVector z' v,?_,hs⟩
    have hb : beta q v = 1 := by
      exact hβ v h₂
    rw [show (beta q • model r.out.val) v = beta q v • model r.out.val v from rfl,hb,one_smul]
    funext i
    change algebraMap (𝓞 K) (LocalField v) u * algebraMap K (LocalField v) (r.out.val i) =
      algebraMap (𝓞 K) (LocalField v) (z' i)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v) (z' i),
      show algebraMap (𝓞 K) K (z' i) = algebraMap (𝓞 K) K u * r.out.val i from he₁ i,
      map_mul,IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v)]

end Four

section Five
open PfaffianWeilGroup PfaffianWeilLocal PfaffianAdelicAction PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

theorem cosets_five (hInv : FisherPfaffianRelativeInvariantInput)
    (hD : FisherPfaffianDiscriminantInput) (N₀ : PfaffianNormalizedPair) :
    ∃ C N : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ q : PfaffianWeilBeta.Class K,
      ∃ A : ℝ, 0 < A ∧ ∀ (x : Fin 50 → K) (P : (Fin 50 → K) → Prop)
        (u : 𝓞 K) (z : Fin 50 → 𝓞 K), (pfaffianScaledDiscriminantData hD).eval z ≠ 0 →
        (∀ i, (z i:K) = (u:K)*x i) →
        ∀ Z : ℝ, orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval z))) ≤ Z →
        (∀ v ∉ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal z), (30:LocalResidue v) ≠ 0 ∧ (1296:LocalResidue v) ≠ 0 ∧ (46656:LocalResidue v) ≠ 0 ∧ N < Nat.card (LocalResidue v)) →
        (∀ v ∉ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal z), beta q v = 1) →
        (∀ y, P y → integralFive q y) →
        (∀ y, P y → ∃ z' : Fin 50 → 𝓞 K, (∀ i, (z' i:K) = (u:K)*y i) ∧
          (pfaffianScaledDiscriminantData hD).eval z' = (pfaffianScaledDiscriminantData hD).eval z ∧ (pfaffianScaledDiscriminantData hD).badIdeal z' = (pfaffianScaledDiscriminantData hD).badIdeal z) →
        Finite (IntegralOrbitQuotient (rationalFive q) x P) ∧
          (Nat.card (IntegralOrbitQuotient (rationalFive q) x P):ℝ) ≤
            A * (((pfaffianScaledDiscriminantData hD).badIdeal z).val.absNorm:ℝ)^C * Z^ε := by
  obtain ⟨C,hC,hB⟩ := PfaffianTorus.pfaffianBadCosetProduct_bound_actual hInv hD (K:=K)
  obtain ⟨M,N,hM⟩ := smoothFive_bound hInv hD N₀ (K:=K)
  obtain ⟨C₀,_,h₀⟩ := allFive_bound hInv (K:=K)
  refine ⟨C,N,hC,fun ε he q => ?_⟩
  obtain ⟨A,hA,h⟩ := arrival_cover (X':=Fin 50 → K) (fun v => liftGroup (algebraMap K (LocalField v)))
    groupU (fun v => beta q v) (rationalFive q) (fun _ hg => hg) M C ε he
  refine ⟨A,hA,fun x P u z hz hz' Z hZ hE hβ hI hP => ?_⟩
  let B := idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal z)
  let H := coeffSupport (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval z))
  let a := diagonalVector z
  have hd (v : FinitePrime K) : integralPolynomialValue v pfaffianDiscriminantPolynomial (a v) ≠ 0 := by
    have hn := (pfaffianScaledDiscriminantData hD).diagonalVector_eval_ne z hz v
    rw [pfaffianScaledDiscriminantData_eval,←pfaffianIntegralPolynomialValue_eq_disc] at hn
    exact (mul_ne_zero_iff.mp hn).2
  refine h x P B H _ Z (Nat.cast_nonneg _) (bad_support (D:=(pfaffianScaledDiscriminantData hD)) z)
    ((support_norm ((pfaffianScaledDiscriminantData hD).eval z)).trans hZ) (fun v => allFive v (a v))
    (fun v => smoothFive v hD (a v)) (fun v => (h₀ v _ (hd v)).1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    apply allFive_one v hInv _ (hd v)
    have ho := unit_target (pfaffianScaledDiscriminantData hD) z hz v hv
    have hne := (pfaffianScaledDiscriminantData hD).diagonalVector_eval_ne z hz v
    rw [pfaffianScaledDiscriminantData_eval,←pfaffianIntegralPolynomialValue_eq_disc] at hne ho
    rw [localNatOrder_mul_of_ne_zero v _ _ (mul_ne_zero_iff.mp hne).1 (hd v)] at ho
    change localNatOrder v (integralPolynomialValue v pfaffianDiscriminantPolynomial (a v)) = 0
    omega
  · rw [Nat.card_congr (Equiv.piCongrRight (fun v : B => allFiveEquiv v.val (a v.val)))]
    exact (hB z hz).2
  · intro v hv
    obtain ⟨_,hb⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hE v hb
    exact hM v h₁ h₂ h₃ h₄ _ (hd v)
  · intro r v
    refine arrival_five q x P u z hz' v r (localVectorIntegral v) (fun i => ?_)
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le (hI _ r.out.property.2 v i)).trans
      (show localValuation v (algebraMap (𝓞 K) (LocalField v) u) ≤ 1 from
        (algebraMap (𝓞 K) (LocalIntegers v) u).property)
  · intro r v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨z',he₁,he₂,he₃⟩ := hP _ r.out.property.2
    refine arrival_five q x P u z hz' v r (goodFive v hD) ?_
    have hs := smooth_target (pfaffianScaledDiscriminantData hD) z' v (by rw [he₂]; exact h₁) (by rw [he₃]; exact h₂)
    refine ⟨diagonalVector z' v,?_,hs⟩
    have hb : beta q v = 1 := by
      exact hβ v h₂
    rw [show (beta q • model r.out.val) v = beta q v • model r.out.val v from rfl,hb,one_smul]
    funext i
    change algebraMap (𝓞 K) (LocalField v) u * algebraMap K (LocalField v) (r.out.val i) =
      algebraMap (𝓞 K) (LocalField v) (z' i)
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v) (z' i),
      show algebraMap (𝓞 K) K (z' i) = algebraMap (𝓞 K) K u * r.out.val i from he₁ i,
      map_mul,IsScalarTower.algebraMap_apply (𝓞 K) K (LocalField v)]

end Five

end SelmerRank.HigherRecord
