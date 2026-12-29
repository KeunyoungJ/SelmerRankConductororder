import SelmerRank.QuarticSmallOrbits
import SelmerRank.DiscriminantInvariantPair
import SelmerRank.InvariantPairIdealFactor
import SelmerRank.RepresentationBadCosetProduct
import SelmerRank.QuarticSingularMass

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Filter MvPolynomial
open scoped Classical NumberField BigOperators

namespace SelmerRank
open QuarticRecords
variable {K : Type} [Field K] [NumberField K]

def integralQuartic (x : Fin 5 → 𝓞 K) : BinaryQuartic K :=
  BinaryQuartic.ofCoeffs (fun i => algebraMap (𝓞 K) K (x i))

omit [NumberField K] in
theorem quarticDeltaStar_eq (x : Fin 5 → 𝓞 K) :
    algebraMap (𝓞 K) K (quarticDeltaStarData.eval x) =
      314928*(integralQuartic x).discInvariant := by
  change (algebraMap (𝓞 K) K) (MvPolynomial.eval x (quarticDeltaStarData.poly (𝓞 K))) = _
  rw [quarticDeltaStarData.eval_map]
  exact quarticDeltaStarData_eval _

omit [NumberField K] in
theorem integralQuartic_disc_ne_zero (x : Fin 5 → 𝓞 K)
    (hx : quarticDeltaStarData.eval x ≠ 0) : (integralQuartic x).discInvariant ≠ 0 := by
  intro h
  exact ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hx) (by
    rw [quarticDeltaStar_eq, h, mul_zero])

theorem integralQuartic_localIntegral (x : Fin 5 → 𝓞 K) (v : FinitePrime K) :
    ((integralQuartic x).map (algebraMap K (LocalField v))).IsLocalIntegral v := by
  exact ⟨(algebraMap (𝓞 K) (LocalIntegers v) (x 0)).property,
    (algebraMap (𝓞 K) (LocalIntegers v) (x 1)).property,
    (algebraMap (𝓞 K) (LocalIntegers v) (x 2)).property,
    (algebraMap (𝓞 K) (LocalIntegers v) (x 3)).property,
    (algebraMap (𝓞 K) (LocalIntegers v) (x 4)).property⟩

theorem integralQuartic_localResidue (x : Fin 5 → 𝓞 K) (v : FinitePrime K) :
    localQuarticResidue v _ (integralQuartic_localIntegral x v) =
      BinaryQuartic.ofCoeffs (fun i => HomogeneousDiscriminant.residueMap v (x i)) := by
  apply BinaryQuartic.eq_of_coeff_eq <;> rfl

theorem quarticDeltaStar_gradient {R : Type} [CommRing R] (x : Fin 5 → R) (i : Fin 5) :
    quarticDeltaStarData.gradient i x = 314928*(BinaryQuartic.ofCoeffs x).gradientDisc i := by
  have hnat (i : Fin 5) (n : ℕ) : MvPolynomial.pderiv i (n : MvPolynomial (Fin 5) R) = 0 := Derivation.map_natCast _ _
  have h2 (i : Fin 5) : MvPolynomial.pderiv i (2:MvPolynomial (Fin 5) R) = 0 := hnat i 2
  have h3 (i : Fin 5) : MvPolynomial.pderiv i (3:MvPolynomial (Fin 5) R) = 0 := hnat i 3
  have h4 (i : Fin 5) : MvPolynomial.pderiv i (4:MvPolynomial (Fin 5) R) = 0 := hnat i 4
  have h9 (i : Fin 5) : MvPolynomial.pderiv i (9:MvPolynomial (Fin 5) R) = 0 := hnat i 9
  have h12 (i : Fin 5) : MvPolynomial.pderiv i (12:MvPolynomial (Fin 5) R) = 0 := hnat i 12
  have h27 (i : Fin 5) : MvPolynomial.pderiv i (27:MvPolynomial (Fin 5) R) = 0 := hnat i 27
  have h72 (i : Fin 5) : MvPolynomial.pderiv i (72:MvPolynomial (Fin 5) R) = 0 := hnat i 72
  have h314928 (i : Fin 5) : MvPolynomial.pderiv i (314928:MvPolynomial (Fin 5) R) = 0 := hnat i 314928
  fin_cases i <;>
  simp [HomogeneousDiscriminant.gradient, HomogeneousDiscriminant.poly,
    quarticDeltaStarData, HomogeneousDiscriminant.scale, quarticDiscriminantData,
    quarticDiscriminantPolynomial, BinaryQuartic.discInvariant, BinaryQuartic.ofCoeffs,
    BinaryQuartic.gradientDisc, BinaryQuartic.gradientI, BinaryQuartic.gradientJ,
    BinaryQuartic.I, BinaryQuartic.J, h2, h3, h4, h9, h12, h27, h72, h314928] <;> ring

theorem disc_eq_trivial_of_fiber {A B : K} (f : quarticInvariantFiber A B) :
    f.val.discInvariant = (trivialQuartic A B).discInvariant := by
  have ha : -f.val.I / 48 = A := f.property.1
  have hb : -f.val.J / 1728 = B := f.property.2.1
  have hi : f.val.I = -48*A := by
    linear_combination -((div_eq_iff (by norm_num : (48:K) ≠ 0)).mp ha)
  have hj : f.val.J = -1728*B := by
    linear_combination -((div_eq_iff (by norm_num : (1728:K) ≠ 0)).mp hb)
  rw [BinaryQuartic.discInvariant, BinaryQuartic.discInvariant, hi, hj,
    (trivialQuartic_invariants A B).1, (trivialQuartic_invariants A B).2]

def scaledQuarticDisc (A B : K) : K := 314928*(trivialQuartic A B).discInvariant

def scaledQuarticSupport (A B : K) : Finset (FinitePrime K) :=
  (eventually_cofinite.mp (coeffOrder_cofinite (scaledQuarticDisc A B))).toFinset

theorem mem_scaledQuarticSupport (A B : K) (v : FinitePrime K) :
    v ∈ scaledQuarticSupport A B ↔ coeffOrder v (scaledQuarticDisc A B) ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem scaledQuarticDisc_eq (x : Fin 5 → 𝓞 K) {A B : K}
    (hf : integralQuartic x ∈ quarticInvariantFiber A B) :
    scaledQuarticDisc A B = algebraMap (𝓞 K) K (quarticDeltaStarData.eval x) := by
  rw [quarticDeltaStar_eq, scaledQuarticDisc, disc_eq_trivial_of_fiber ⟨_,hf⟩]

theorem quartic_fiberOrder_le (x : Fin 5 → 𝓞 K) (hx : quarticDeltaStarData.eval x ≠ 0)
    {A B : K} (hf : integralQuartic x ∈ quarticInvariantFiber A B) (v : FinitePrime K) :
    fiberOrder A B v ≤ (coeffOrder v (scaledQuarticDisc A B)).toNat := by
  have hd := integralQuartic_disc_ne_zero x hx
  have he : (integralQuartic x).discInvariant = (trivialQuartic A B).discInvariant :=
    disc_eq_trivial_of_fiber ⟨integralQuartic x,hf⟩
  have hν := globalInteger_coeffOrder_nonneg v (314928:𝓞 K)
  have hν' : 0 ≤ coeffOrder v (314928:K) := by
    rw [show (314928:K) = algebraMap (𝓞 K) K (314928:𝓞 K) from (map_ofNat _ _).symm]
    exact hν
  rw [fiberOrder, scaledQuarticDisc, ← he, coeffOrder_mul v (by norm_num) hd]
  omega

theorem quartic_support_norm_le (x : Fin 5 → 𝓞 K) {A B : K}
    (hf : integralQuartic x ∈ quarticInvariantFiber A B) :
    primeSetNorm (scaledQuarticSupport A B) ≤
      orderProduct (fun v => coeffOrder v (scaledQuarticDisc A B)) := by
  let S := scaledQuarticSupport A B
  rw [orderProduct_eq_prod _ S (fun v hv => not_not.mp (fun h => hv ((mem_scaledQuarticSupport A B v).mpr h)))]
  unfold primeSetNorm
  apply Finset.prod_le_prod₀ (fun v _ => (primeNorm_pos v).le)
  intro v hv
  have hne := (mem_scaledQuarticSupport A B v).mp hv
  have hν : 0 ≤ coeffOrder v (scaledQuarticDisc A B) := by
    rw [scaledQuarticDisc_eq x hf]
    exact globalInteger_coeffOrder_nonneg v _
  simpa only [zpow_one] using (zpow_le_zpow_right₀ (primeNorm_one_le v) (show (1:ℤ) ≤ coeffOrder v (scaledQuarticDisc A B) by omega))

theorem quarticBadOrder_le_scaled (x : Fin 5 → 𝓞 K) {A B : K}
    (hf : integralQuartic x ∈ quarticInvariantFiber A B) (v : FinitePrime K) :
    quarticDeltaStarData.badOrder x v ≤ (coeffOrder v (scaledQuarticDisc A B)).toNat := by
  rw [scaledQuarticDisc_eq x hf]
  exact quarticDeltaStarData.badOrder_le x v

theorem quartic_badSupport_subset (x : Fin 5 → 𝓞 K) {A B : K}
    (hf : integralQuartic x ∈ quarticInvariantFiber A B) :
    idealPrimeSupport (quarticDeltaStarData.badIdeal x) ⊆ scaledQuarticSupport A B := by
  intro v hv
  have h := (mem_idealPrimeSupport _ _).mp hv
  rw [quarticDeltaStarData.badIdeal_multiplicity] at h
  apply (mem_scaledQuarticSupport A B v).mpr
  intro hz
  have hle := quarticBadOrder_le_scaled x hf v
  rw [hz, Int.toNat_zero] at hle
  omega

theorem quartic_goodRecord (x : Fin 5 → 𝓞 K) (hx : quarticDeltaStarData.eval x ≠ 0)
    {A B : K} (hf : integralQuartic x ∈ quarticInvariantFiber A B)
    (v : FinitePrime K) (hv : v ∈ scaledQuarticSupport A B)
    (ht : v ∉ idealPrimeSupport (quarticDeltaStarData.badIdeal x)) :
    (6:𝓞 K) ∉ v.asIdeal ∧
      localQuarticSmooth v _ (integralQuartic_localIntegral x v) := by
  let D := quarticDeltaStarData
  have hz : D.badOrder x v = 0 := by
    have h := not_not.mp (fun hn => ht ((mem_idealPrimeSupport _ _).mpr hn))
    rwa [D.badIdeal_multiplicity] at h
  have hn := (mem_scaledQuarticSupport A B v).mp hv
  rw [scaledQuarticDisc_eq x hf] at hn
  have hν := globalInteger_coeffOrder_nonneg v (D.eval x)
  change coeffOrder v (algebraMap (𝓞 K) K (D.eval x)) ≠ 0 at hn
  have hp : 0 < (coeffOrder v (algebraMap (𝓞 K) K (D.eval x))).toNat := by omega
  have hbad : ¬(v ∈ D.exceptionalPlaces K ∨ D.singular (fun i => HomogeneousDiscriminant.residueMap v (x i))) := by
    intro hh
    have he := hz
    change (if _ then _ else 0) = 0 at he
    rw [ite_eq_left hh] at he
    omega
  have h6 : (6:𝓞 K) ∉ v.asIdeal := by
    intro h
    exact hbad (Or.inl (quarticDiscriminantData.scale_exceptional_wild 314928
      (by decide) (by decide) v h))
  refine ⟨h6, ?_⟩
  have hd : HomogeneousDiscriminant.residueMap v (D.eval x) = 0 := by
    apply (HomogeneousDiscriminant.residueMap_eq_zero v _).mpr
    have he := (globalInteger_mem_primePower_iff v (D.eval x) hx 1).mpr (by omega)
    simpa using he
  change HomogeneousDiscriminant.residueMap v (MvPolynomial.eval x (D.poly (𝓞 K))) = 0 at hd
  rw [D.eval_map] at hd
  rw [localQuarticSmooth, integralQuartic_localResidue]
  by_contra! h
  apply hbad
  right
  refine ⟨hd, fun i => ?_⟩
  rw [quarticDeltaStar_gradient, h i, mul_zero]

theorem quartic_mem_smallModel_of_badIdeal (x : Fin 5 → 𝓞 K)
    (hx : quarticDeltaStarData.eval x ≠ 0) {A B : K}
    (hf : integralQuartic x ∈ quarticInvariantFiber A B) (L : ℝ)
    (hL : ((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ) ≤ L) :
    ∃ T ∈ records A B (scaledQuarticSupport A B) L,
      quarticIntegralRecord (scaledQuarticSupport A B) T (integralQuartic x) := by
  let D := quarticDeltaStarData
  let T := idealPrimeSupport (D.badIdeal x)
  let S := scaledQuarticSupport A B
  have hsub : T ⊆ S := quartic_badSupport_subset x hf
  refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_, ?_⟩, ?_⟩
  · intro v hv
    exact (quartic_goodRecord x hx hf v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2).1
  · apply le_trans _ hL
    rw [idealNorm_prod]
    apply Finset.prod_le_prod₀ (fun v _ => pow_nonneg (primeNorm_pos v).le _)
    intro v hv
    rw [D.badIdeal_multiplicity]
    have h := D.badOrder_eq_localNatOrder x hx v hv
    have h' : D.badOrder x v = (coeffOrder v (scaledQuarticDisc A B)).toNat := by
      rw [scaledQuarticDisc_eq x hf, h]
      change localNatOrder v (MvPolynomial.eval (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (x i)) (D.poly (LocalIntegers v))) = _
      rw [← D.eval_map]
      exact localNatOrder_globalInteger v (D.eval x) hx
    rw [h']
    exact pow_le_pow_right₀ (primeNorm_one_le v) (quartic_fiberOrder_le x hx hf v)
  · intro v
    refine ⟨integralQuartic_localIntegral x v, fun hv => ?_⟩
    exact (quartic_goodRecord x hx hf v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2).2


/-- Integral quartics in a fixed invariant fiber and with the actual
scaled bad ideal bounded by L. Equivalence is projective integral
equivalence of their underlying rational models. -/
abbrev ActualQuarticBadModel (A B : K) (L : ℝ) :=
  {x : Fin 5 → 𝓞 K // integralQuartic x ∈ quarticInvariantFiber A B ∧
    quarticDeltaStarData.eval x ≠ 0 ∧ ((quarticDeltaStarData.badIdeal x).val.absNorm:ℝ) ≤ L}

def actualQuarticBadRel (A B : K) (L : ℝ) : Setoid (ActualQuarticBadModel A B L) :=
  Setoid.comap (fun x => integralQuartic x.val)
    (MulAction.orbitRel (globalQuarticIntegralSubgroup K) (BinaryQuartic K))

abbrev ActualQuarticBadOrbits (A B : K) (L : ℝ) :=
  Quotient (actualQuarticBadRel A B L)

def actualQuarticBadToSmall {A B : K} {L : ℝ} (x : ActualQuarticBadModel A B L) :
    SmallModel A B (scaledQuarticSupport A B) L :=
  ⟨⟨integralQuartic x.val,x.property.1⟩,
    quartic_mem_smallModel_of_badIdeal x.val x.property.2.1 x.property.1 L x.property.2.2⟩

def actualQuarticBadOrbitMap {A B : K} {L : ℝ} :
    ActualQuarticBadOrbits A B L → SmallOrbits A B (scaledQuarticSupport A B) L :=
  Quotient.map actualQuarticBadToSmall (fun _ _ h=>h)

theorem actualQuarticBadOrbitMap_injective {A B : K} {L : ℝ} :
    Function.Injective (actualQuarticBadOrbitMap (A:=A) (B:=B) (L:=L)) := by
  intro u v h
  induction u using Quotient.inductionOn with
  | _ x =>
    induction v using Quotient.inductionOn with
    | _ y =>
      change Quotient.mk (smallRel A B (scaledQuarticSupport A B) L) (actualQuarticBadToSmall x) =
        Quotient.mk _ (actualQuarticBadToSmall y) at h
      have hr := Quotient.exact (s:=smallRel A B (scaledQuarticSupport A B) L) h
      exact Quotient.sound hr

theorem actualQuarticBadOrbits_bound (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (A B : K) (L Z : ℝ),
      0 ≤ L → orderProduct (fun v=>coeffOrder v (scaledQuarticDisc A B)) ≤ Z →
      Finite (ActualQuarticBadOrbits A B L) ∧
        (Nat.card (ActualQuarticBadOrbits A B L):ℝ) ≤ c*L^5*Z^ε := by
  obtain ⟨c,hc,h⟩ := quarticSmallOrbits_bound (K:=K) C hf ε he
  refine ⟨c,hc,?_⟩
  intro A B L Z hL hZ
  by_cases hne : Nonempty (ActualQuarticBadModel A B L)
  · obtain ⟨x⟩ := hne
    have hn : (trivialQuartic A B).nonsingular := by
      change (trivialQuartic A B).discInvariant ≠ 0
      rw [← disc_eq_trivial_of_fiber (⟨integralQuartic x.val,x.property.1⟩ : quarticInvariantFiber A B)]
      exact integralQuartic_disc_ne_zero x.val x.property.2.1
    have hs (v : FinitePrime K) (hv : v ∉ scaledQuarticSupport A B) :
        fiberOrder A B v = 0 := by
      have he := quartic_fiberOrder_le x.val x.property.2.1 x.property.1 v
      have hz : coeffOrder v (scaledQuarticDisc A B)=0 :=
        not_not.mp (fun h => hv ((mem_scaledQuarticSupport A B v).mpr h))
      rw [hz, Int.toNat_zero] at he
      omega
    obtain ⟨hfin,hcard⟩ := h A B hn (scaledQuarticSupport A B) hs L Z hL
      ((quartic_support_norm_le x.val x.property.1).trans hZ)
    let := hfin
    refine ⟨Finite.of_injective _ (actualQuarticBadOrbitMap_injective (A:=A) (B:=B) (L:=L)), ?_⟩
    have hle := Nat.card_le_card_of_injective _ (actualQuarticBadOrbitMap_injective (A:=A) (B:=B) (L:=L))
    exact (by exact_mod_cast hle : (Nat.card (ActualQuarticBadOrbits A B L):ℝ) ≤
        Nat.card (SmallOrbits A B (scaledQuarticSupport A B) L)).trans hcard
  · let : IsEmpty (ActualQuarticBadModel A B L) := not_nonempty_iff.mp hne
    have hEmpty : IsEmpty (ActualQuarticBadOrbits A B L) := ⟨fun q=>isEmptyElim q.out⟩
    let := hEmpty
    refine ⟨inferInstance,?_⟩
    rw [(Nat.card_eq_zero.mpr (Or.inl hEmpty)),Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hc (pow_nonneg hL _)) (Real.rpow_nonneg (le_trans
      (orderProduct_pos _ (coeffOrder_cofinite _)).le hZ) _)


theorem integralQuartic_cleared_pair (x : Fin 5 → 𝓞 K)
    (hx : quarticDeltaStarData.eval x ≠ 0) :
    (quarticDeltaStarInvariantPair.pairOfVector x hx).val =
      ((6:K)^4*(integralQuartic x).normalizedA,(6:K)^6*(integralQuartic x).normalizedB) := by
  apply Prod.ext
  · rw [IntegralInvariantDiscriminant.pairOfVector_A]
    simp [IntegralInvariantDiscriminant.evalA,quarticDeltaStarInvariantPair,
      integralQuartic,BinaryQuartic.normalizedA,BinaryQuartic.ofCoeffs,BinaryQuartic.I]
    norm_num only [map_ofNat]
    ring
  · rw [IntegralInvariantDiscriminant.pairOfVector_B]
    simp [IntegralInvariantDiscriminant.evalB,quarticDeltaStarInvariantPair,
      integralQuartic,BinaryQuartic.normalizedB,BinaryQuartic.ofCoeffs,BinaryQuartic.J]
    norm_num only [map_ofNat]
    ring

def quarticNormalizedPair (f : BinaryQuartic K) (hf : f.nonsingular) : Pair K :=
  ⟨(f.normalizedA,f.normalizedB),by
    intro h
    apply hf
    dsimp [BinaryQuartic.normalizedA,BinaryQuartic.normalizedB] at h
    linear_combination (-110592)*h⟩

theorem integralQuartic_pairClass_eq (x : Fin 5 → 𝓞 K)
    (hx : quarticDeltaStarData.eval x ≠ 0) :
    pairClass (quarticNormalizedPair (integralQuartic x) (integralQuartic_disc_ne_zero x hx)) =
      pairClass (quarticDeltaStarInvariantPair.pairOfVector x hx) := by
  apply Quotient.sound
  refine ⟨Units.mk0 (6:K) (by norm_num), ?_, ?_⟩
  · have h := congrArg Prod.fst (integralQuartic_cleared_pair x hx)
    exact h
  · have h := congrArg Prod.snd (integralQuartic_cleared_pair x hx)
    exact h

end SelmerRank
