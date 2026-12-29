import SelmerRank.HigherOrbitPartition

/-! Combine the rational fiber bound with the shifted integral coset
bound and the number of possible bad supports. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherSiegel HigherWeilNormalized HomogeneousDiscriminant

variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    {D : HomogeneousDiscriminant n e} (I : IntegralInvariantDiscriminant D)
    {G : Type} [Group G] [MulAction G (Fin (n+1) → K)]

theorem cleared_orbit_count (Γ : Subgroup G) (P : (Fin (n+1) → K) → Prop)
    (u : 𝓞 K) (r : Pair K) (Z L R A B ε : ℝ) (C : ℕ)
    (hZ : 0 < Z) (hL : 0 ≤ L) (hR : 0 ≤ R) (hA : 0 < A) (hB : 0 < B) (he : 0 < ε)
    (hsub : ∀ H : Finset (FinitePrime K), (2:ℝ)^H.card ≤ B * (primeSetNorm H)^ε)
    (hz : ∀ x, P x → ∃ z : Fin (n+1) → 𝓞 K, (∀ i, (z i:K) = (u:K)*x i) ∧
      ∃ hd : D.eval z ≠ 0, I.pairOfVector z hd = r ∧
        orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (D.eval z))) ≤ Z ∧
        ((D.badIdeal z).val.absNorm:ℝ) ≤ L)
    (hr : primeSetNorm (coeffSupport (shortCurve r).Δ) ≤ Z →
      ∀ {X : Type} (y : X → Fin (n+1) → K),
        (∀ i j, y j ∈ MulAction.orbit G (y i) → i = j) → (∀ i, P (y i)) →
        (∀ i, ∃ z : Fin (n+1) → 𝓞 K, ∀ j, (z j:K) = (u:K)*y i j) →
        Finite X ∧ (Nat.card X:ℝ) ≤ R*Z^ε)
    (h : ∀ x, P x → ∀ Q : (Fin (n+1) → K) → Prop, ∀ z : Fin (n+1) → 𝓞 K,
      D.eval z ≠ 0 → (∀ i, (z i:K) = (u:K)*x i) →
      orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (D.eval z))) ≤ Z →
      (∀ y, Q y → P y) →
      (∀ y, Q y → ∃ z' : Fin (n+1) → 𝓞 K, (∀ i, (z' i:K) = (u:K)*y i) ∧
        D.eval z' = D.eval z ∧ D.badIdeal z' = D.badIdeal z) →
      Finite (IntegralOrbitQuotient Γ x Q) ∧
        (Nat.card (IntegralOrbitQuotient Γ x Q):ℝ) ≤ A * ((D.badIdeal z).val.absNorm:ℝ)^C * Z^ε) :
    Finite (modelOrbits Γ P) ∧ (Nat.card (modelOrbits Γ P):ℝ) ≤
      R*B*A * L^C * Z^(3*ε) := by
  by_cases hn : Nonempty {x // P x}
  · choose z hu hd hp hc hl using hz
    let x := hn.some
    let d := D.eval (z x.val x.property)
    have hdisc (y) (hy : P y) : (shortCurve r).Δ = algebraMap (𝓞 K) K (D.eval (z y hy)) := by
      rw [←hp y hy,I.pairOfVector_discriminant]
    have heq (y) (hy : P y) : D.eval (z y hy) = d :=
      RingOfIntegers.coe_injective ((hdisc y hy).symm.trans (hdisc x.val x.property))
    have hs : primeSetNorm (coeffSupport (shortCurve r).Δ) ≤ Z := by
      rw [hdisc x.val x.property]
      exact (support_norm d).trans (hc x.val x.property)
    have hrat := hr hs (fun a : modelOrbits G P => a.out.val)
      (fun i j hij => by rw [←Quotient.out_eq i,←Quotient.out_eq j]; exact Quotient.sound (MulAction.mem_orbit_symm.mp hij))
      (fun a => a.out.property) (fun a => ⟨_,hu a.out.val a.out.property⟩)
    have hh := orbit_support_bound D Γ P d z heq _ (A * L^C * Z^ε) B Z ε
      (by positivity) hB he hsub (hc x.val x.property) hrat (by
        intro y hy Q hQ
        obtain ⟨hf,hb⟩ := h y hy Q _ (hd y hy) (hu y hy) (hc y hy)
          (fun t ht => (hQ t ht).choose) (fun t ht => by
            obtain ⟨ht',he'⟩ := hQ t ht
            exact ⟨_,hu t ht',(heq t ht').trans (heq y hy).symm,he'⟩)
        exact ⟨hf,hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hl y hy) C) hA.le) (by positivity))⟩)
    refine ⟨hh.1,hh.2.trans_eq ?_⟩
    rw [mul_comm 3 ε,Real.rpow_mul hZ.le,Real.rpow_ofNat]
    ring
  · let : IsEmpty {x // P x} := not_nonempty_iff.mp hn
    refine ⟨inferInstance,?_⟩
    rw [show Nat.card (modelOrbits Γ P) = 0 by simp,Nat.cast_zero]
    positivity


def orbitPrimes (S : Finset (FinitePrime K)) (N : ℕ) : Finset (FinitePrime K) :=
  S ∪ (smallPrimes_finite K N).toFinset ∪ coeffSupport ((30:𝓞 K):K)

theorem orbitPrimes_outside (S : Finset (FinitePrime K)) (N : ℕ)
    (v : FinitePrime K) (hv : v ∉ orbitPrimes S N) :
    v ∉ S ∧ v ∉ wildPlaces K ∧ (5:𝓞 K) ∉ v.asIdeal ∧
    (24:LocalResidue v) ≠ 0 ∧ (331776:LocalResidue v) ≠ 0 ∧ (191102976:LocalResidue v) ≠ 0 ∧
    (30:LocalResidue v) ≠ 0 ∧ (1296:LocalResidue v) ≠ 0 ∧ (46656:LocalResidue v) ≠ 0 ∧
    N < Nat.card (LocalResidue v) := by
  simp only [orbitPrimes,Finset.mem_union,Set.Finite.mem_toFinset,smallPrimes,Set.mem_ofPred_eq,
    mem_coeffSupport,not_or,not_not] at hv
  obtain ⟨⟨hs,h₆,hN⟩,h₃₀⟩ := hv
  have h : (30:𝓞 K) ∉ v.asIdeal := by
    intro hp
    have hn : (30:𝓞 K) ≠ 0 := by norm_num
    have he := (globalInteger_mem_primePower_iff v _ hn 1).mp (by rw [pow_one]; exact hp)
    exact (not_le_of_gt (show (0:ℤ) < 1 by norm_num)) (h₃₀ ▸ he)
  have h₅ : (5:𝓞 K) ∉ v.asIdeal := by
    intro hp
    apply h
    rw [show (30:𝓞 K) = 6*5 by norm_num]
    exact Ideal.mul_mem_left _ _ hp
  have h₃₀' : (30:LocalResidue v) ≠ 0 := by
    have hm := mt (residueMap_eq_zero v (30:𝓞 K)).mp h
    rw [map_ofNat] at hm
    exact hm
  have h₂ := tameResidue_two_ne_zero v h₆
  have h₃ := tameResidue_three_ne_zero v h₆
  have h₆' : (6:LocalResidue v) ≠ 0 := by
    rw [show (6:LocalResidue v) = 2*3 by norm_num]
    exact mul_ne_zero h₂ h₃
  have h₂₄ : (24:LocalResidue v) ≠ 0 := by
    rw [show (24:LocalResidue v) = 2^3*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h₂) h₃
  refine ⟨hs,mt (mem_wildPlaces v).mp h₆,h₅,h₂₄,?_,?_,h₃₀',?_,?_,?_⟩
  · rw [show (331776:LocalResidue v) = 24^4 by norm_num]
    exact pow_ne_zero _ h₂₄
  · rw [show (191102976:LocalResidue v) = 24^6 by norm_num]
    exact pow_ne_zero _ h₂₄
  · rw [show (1296:LocalResidue v) = 6^4 by norm_num]
    exact pow_ne_zero _ h₆'
  · rw [show (46656:LocalResidue v) = 6^6 by norm_num]
    exact pow_ne_zero _ h₆'
  · rw [localResidueField_card]
    exact lt_of_not_ge hN

theorem orbitPrimes_forced (S : Finset (FinitePrime K)) (N : ℕ)
    (k : ℕ) (hk : 0 < k) (hA : I.A.IsHomogeneous (4*k)) (hB : I.B.IsHomogeneous (6*k))
    (z : Fin (n+1) → 𝓞 K) (hz : D.eval z ≠ 0)
    (h : ∀ v ∈ orbitPrimes S N, ∀ i, residueMap v (z i) = 0) :
    orbitPrimes S N ⊆ idealPrimeSupport (D.badIdeal z) :=
  fun v hv' => forced_bad I k hk hA hB z hz v (h v hv')


section Four

open QuadricWeilGroup QuadricAdelicAction QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction
variable (hRed : ReductionLawInput K) (hI : LocalInertiaCriterion K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

local instance orbitFourAction : MulAction (GroupFour K) (Fin (19+1) → K) := QuadricAdelicAction.action K

include hRed hI hf in
theorem orbit_bound_four (hL : LowFour K) :
    ∃ c : ℕ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ (q : QuadricWeilBeta.Class K) (S : Finset (FinitePrime K)),
      ∃ (u : 𝓞 K) (_hu : (u:K) ≠ 0) (A : ℝ), 0 ≤ A ∧
        (∀ v ∈ S, 1 ≤ coeffOrder v (u:K)) ∧
        (∀ y, integralFour q y → ∃ z : Fin 20 → 𝓞 K, ∀ i, (z i:K) = (u:K)*y i) ∧
        ∀ (p : Pair K) (P : (Fin 20 → K) → Prop) (Z L : ℝ), 0 < Z → 0 ≤ L →
          (∀ x, P x → integralFour q x ∧ invFour x 0 = p.val.1 ∧ invFour x 1 = p.val.2) →
          (∀ x, P x → ∀ z : Fin 20 → 𝓞 K, (∀ j, (z j:K) = (u:K)*x j) →
            orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K (quadricDeltaStarData.eval z))) ≤ Z ∧
            ((quadricDeltaStarData.badIdeal z).val.absNorm:ℝ) ≤ L) →
          Finite (modelOrbits (rationalFour q) P) ∧ (Nat.card (modelOrbits (rationalFour q) P):ℝ) ≤
            A * L^c * Z^ε := by
  obtain ⟨c,N,hc,hcos⟩ := cosets_four (K:=K)
  refine ⟨c,hc,fun ε he q S => ?_⟩
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R,hR,hr⟩ := cleared_rational_four hRed hI C hf hL η hη
  obtain ⟨A,hA,h⟩ := hcos η hη q
  obtain ⟨B,hB',hsub⟩ := const_pow_primeSet_small_exponent (K:=K) 2 η hη
  obtain ⟨E,hE⟩ := QuadricWeilBeta.beta_support K
  obtain ⟨a,ha,ht⟩ := beta_four q
  let F := orbitPrimes (S ∪ E) N
  obtain ⟨u,hu,hv,hz⟩ := clearing_scalar (m:=20) F a ha
  refine ⟨u,hu,R*B*A,by positivity,fun v hv' => hv v
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv'))),
    fun y hy => ⟨_,(hz y (ht y hy)).choose_spec.1⟩,fun p P Z L hZ hL' hp hb => ?_⟩
  have h0 (x) (hx : P x) (z : Fin 20 → 𝓞 K) (hz' : ∀ j, (z j:K) = (u:K)*x j) :
      quadricDeltaStarData.eval z ≠ 0 := by
    have hd : quadricDeltaStarData.eval x = 24^12 * (shortCurve p).Δ := by
      rw [quadricDeltaStarInvariantPair.eval_formula,shortCurve_discriminant,←(hp x hx).2.1,←(hp x hx).2.2]
      simp only [invFour,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    intro h₀
    have h₁ := clearing_eval quadricDeltaStarData u x z hz'
    rw [h₀,map_zero,hd] at h₁
    exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) h₁.symm
  have ht' (x) (hx : P x) (z : Fin 20 → 𝓞 K) (hz' : ∀ j, (z j:K) = (u:K)*x j) :
      F ⊆ idealPrimeSupport (quadricDeltaStarData.badIdeal z) := by
    obtain ⟨w,hw,hw'⟩ := hz x (ht x (hp x hx).1)
    have heq : z = w := funext fun j => RingOfIntegers.coe_injective ((hz' j).trans (hw j).symm)
    subst w
    exact orbitPrimes_forced quadricDeltaStarInvariantPair _ N 2 (by decide)
      quadricInvariantPair_homogeneous.1 quadricInvariantPair_homogeneous.2 z (h0 x hx z hz') hw'
  let r := twistPair (clearingFourUnit u hu ^ 2) p
  have hs (v : FinitePrime K) (hn : v ∉ coeffSupport (shortCurve r).Δ)
      (x : Fin 20 → K) (hx : P x) : v ∉ F := by
    obtain ⟨z,hz',_⟩ := hz x (ht x (hp x hx).1)
    have heq := cleared_pair_four u hu x z (h0 x hx z hz') hz' p (hp x hx).2
    rw [show r = _ from heq.symm,quadricDeltaStarInvariantPair.pairOfVector_discriminant] at hn
    exact fun h₀ => hn (bad_support (D:=quadricDeltaStarData) z (ht' x hx z hz' h₀))
  rw [show ε = 3*η by unfold η; ring]
  apply cleared_orbit_count quadricDeltaStarInvariantPair (rationalFour q) P u r Z L R A B η c hZ hL' hR hA hB' hη
    (by simpa using hsub)
  · intro x hx
    obtain ⟨z,hz',_⟩ := hz x (ht x (hp x hx).1)
    exact ⟨z,hz',h0 x hx z hz',cleared_pair_four u hu x z (h0 x hx z hz') hz' p (hp x hx).2,
      hb x hx z hz'⟩
  · intro hZ' X y hy hi hy'
    by_cases hX : Nonempty X
    · have hout (v) (hn : v ∉ coeffSupport (shortCurve r).Δ) :=
        orbitPrimes_outside _ N v (hs v hn (y hX.some) (hi _))
      refine hr q u hu p Z hZ' (fun v hv' => by_contra fun hn => (hout v hn).2.1 hv')
        (fun v hn => ?_) y hy (fun i => (hp _ (hi i)).2) (fun i => (hp _ (hi i)).1) hy'
      intro h₄
      exact mt (mem_wildPlaces v).mpr (hout v hn).2.1 (by
        have h₂ := (v.isPrime.mem_or_mem (show (2:𝓞 K)*2 ∈ v.asIdeal by
          rw [show (2:𝓞 K)*2 = 4 by norm_num]; exact h₄)).elim id id
        rw [show (6:𝓞 K) = 3*2 by norm_num]
        exact Ideal.mul_mem_left _ _ h₂)
    · let : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨inferInstance,by rw [show Nat.card X = 0 by simp,Nat.cast_zero]; positivity⟩
  · intro x hx Q z hd hz' hZ' hQ hQ'
    have hout (v) (hn : v ∉ idealPrimeSupport (quadricDeltaStarData.badIdeal z)) :=
      orbitPrimes_outside _ N v (fun hv' => hn (ht' x hx z hz' hv'))
    refine h x Q u z hd hz' Z hZ' (fun v hn => ?_)
      (fun v hn => hE v (fun h₀ => (hout v hn).1 (Finset.mem_union_right _ h₀)) q)
      (fun y hy => (hp y (hQ y hy)).1) hQ'
    obtain ⟨_,_,_,h₁,h₂,h₃,_,_,_,h₇⟩ := hout v hn
    exact ⟨h₁,h₂,h₃,h₇⟩

end Four


section Five

open PfaffianWeilGroup PfaffianAdelicAction PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction
variable (hRed : ReductionLawInput K) (hI : LocalInertiaCriterion K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)

local instance orbitFiveAction : MulAction (GroupFive K) (Fin (49+1) → K) := PfaffianAdelicAction.action K

include hRed hI hf in
theorem orbit_bound_five (hInv : FisherPfaffianRelativeInvariantInput) (hD : FisherPfaffianDiscriminantInput)
    (N₀ : PfaffianNormalizedPair) (hB : BhargavaHoPfaffianOrbit) (hL : LowFive K) :
    ∃ c : ℕ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ (q : PfaffianWeilBeta.Class K) (S : Finset (FinitePrime K)),
      ∃ (u : 𝓞 K) (_hu : (u:K) ≠ 0) (A : ℝ), 0 ≤ A ∧
        (∀ v ∈ S, 1 ≤ coeffOrder v (u:K)) ∧
        (∀ y, integralFive q y → ∃ z : Fin 50 → 𝓞 K, ∀ i, (z i:K) = (u:K)*y i) ∧
        ∀ (p : Pair K) (P : (Fin 50 → K) → Prop) (Z L : ℝ), 0 < Z → 0 ≤ L →
          (∀ x, P x → integralFive q x ∧ invFive hD N₀ x 0 = p.val.1 ∧ invFive hD N₀ x 1 = p.val.2) →
          (∀ x, P x → ∀ z : Fin 50 → 𝓞 K, (∀ j, (z j:K) = (u:K)*x j) →
            orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K ((pfaffianScaledDiscriminantData hD).eval z))) ≤ Z ∧
            (((pfaffianScaledDiscriminantData hD).badIdeal z).val.absNorm:ℝ) ≤ L) →
          Finite (modelOrbits (rationalFive q) P) ∧ (Nat.card (modelOrbits (rationalFive q) P):ℝ) ≤
            A * L^c * Z^ε := by
  obtain ⟨c,N,hc,hcos⟩ := cosets_five hInv hD N₀ (K:=K)
  refine ⟨c,hc,fun ε he q S => ?_⟩
  let η := ε / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R,hR,hr⟩ := cleared_rational_five hRed hI C hf hInv hD N₀ hB hL η hη
  obtain ⟨A,hA,h⟩ := hcos η hη q
  obtain ⟨B,hB',hsub⟩ := const_pow_primeSet_small_exponent (K:=K) 2 η hη
  obtain ⟨E,hE⟩ := PfaffianWeilBeta.beta_support K
  obtain ⟨a,ha,ht⟩ := beta_five q
  let F := orbitPrimes (S ∪ E) N
  obtain ⟨u,hu,hv,hz⟩ := clearing_scalar (m:=50) F a ha
  refine ⟨u,hu,R*B*A,by positivity,fun v hv' => hv v
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv'))),
    fun y hy => ⟨_,(hz y (ht y hy)).choose_spec.1⟩,fun p P Z L hZ hL' hp hb => ?_⟩
  have h0 (x) (hx : P x) (z : Fin 50 → 𝓞 K) (hz' : ∀ j, (z j:K) = (u:K)*x j) :
      (pfaffianScaledDiscriminantData hD).eval z ≠ 0 := by
    have hd : (pfaffianScaledDiscriminantData hD).eval x = 6^12 * (shortCurve p).Δ := by
      rw [(pfaffianActualInvariantPair hD N₀).eval_formula,shortCurve_discriminant,←(hp x hx).2.1,←(hp x hx).2.2]
      simp only [invFive,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    intro h₀
    have h₁ := clearing_eval (pfaffianScaledDiscriminantData hD) u x z hz'
    rw [h₀,map_zero,hd] at h₁
    exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (by norm_num) (shortCurve p).Δ'.ne_zero) h₁.symm
  have ht' (x) (hx : P x) (z : Fin 50 → 𝓞 K) (hz' : ∀ j, (z j:K) = (u:K)*x j) :
      F ⊆ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal z) := by
    obtain ⟨w,hw,hw'⟩ := hz x (ht x (hp x hx).1)
    have heq : z = w := funext fun j => RingOfIntegers.coe_injective ((hz' j).trans (hw j).symm)
    subst w
    exact orbitPrimes_forced (pfaffianActualInvariantPair hD N₀) _ N 5 (by decide)
      (pfaffianActualInvariantPair_homogeneous hD N₀).1 (pfaffianActualInvariantPair_homogeneous hD N₀).2 z (h0 x hx z hz') hw'
  let r := twistPair (clearingFiveUnit u hu ^ 2) p
  have hs (v : FinitePrime K) (hn : v ∉ coeffSupport (shortCurve r).Δ)
      (x : Fin 50 → K) (hx : P x) : v ∉ F := by
    obtain ⟨z,hz',_⟩ := hz x (ht x (hp x hx).1)
    have heq := cleared_pair_five hD N₀ u hu x z (h0 x hx z hz') hz' p (hp x hx).2
    rw [show r = _ from heq.symm,(pfaffianActualInvariantPair hD N₀).pairOfVector_discriminant] at hn
    exact fun h₀ => hn (bad_support (D:=(pfaffianScaledDiscriminantData hD)) z (ht' x hx z hz' h₀))
  rw [show ε = 3*η by unfold η; ring]
  apply cleared_orbit_count (pfaffianActualInvariantPair hD N₀) (rationalFive q) P u r Z L R A B η c hZ hL' hR hA hB' hη
    (by simpa using hsub)
  · intro x hx
    obtain ⟨z,hz',_⟩ := hz x (ht x (hp x hx).1)
    exact ⟨z,hz',h0 x hx z hz',cleared_pair_five hD N₀ u hu x z (h0 x hx z hz') hz' p (hp x hx).2,
      hb x hx z hz'⟩
  · intro hZ' X y hy hi hy'
    by_cases hX : Nonempty X
    · have hout (v) (hn : v ∉ coeffSupport (shortCurve r).Δ) :=
        orbitPrimes_outside _ N v (hs v hn (y hX.some) (hi _))
      refine hr q u hu p Z hZ' (fun v hv' => by_contra fun hn => (hout v hn).2.1 hv')
        (fun v hn => ?_) y hy (fun i => (hp _ (hi i)).2) (fun i => (hp _ (hi i)).1) hy'
      exact (hout v hn).2.2.1
    · let : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨inferInstance,by rw [show Nat.card X = 0 by simp,Nat.cast_zero]; positivity⟩
  · intro x hx Q z hd hz' hZ' hQ hQ'
    have hout (v) (hn : v ∉ idealPrimeSupport ((pfaffianScaledDiscriminantData hD).badIdeal z)) :=
      orbitPrimes_outside _ N v (fun hv' => hn (ht' x hx z hz' hv'))
    refine h x Q u z hd hz' Z hZ' (fun v hn => ?_)
      (fun v hn => hE v (fun h₀ => (hout v hn).1 (Finset.mem_union_right _ h₀)) q)
      (fun y hy => (hp y (hQ y hy)).1) hQ'
    obtain ⟨_,_,_,_,_,_,h₄,h₅,h₆,h₇⟩ := hout v hn
    exact ⟨h₄,h₅,h₆,h₇⟩

end Five

end SelmerRank.HigherRecord
