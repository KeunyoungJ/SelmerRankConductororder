import SelmerRank.BalancedInvariantPairs

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Filter Asymptotics
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev NonsingularIntegralQuartic (K : Type) [Field K] [NumberField K] :=
  {x : Fin 5 → 𝓞 K // quarticDeltaStarData.eval x≠0}

def quarticClearedPair (x : NonsingularIntegralQuartic K) : Pair K :=
  quarticDeltaStarInvariantPair.pairOfVector x.val x.property

def quarticSmallBadTailCondition (x : NonsingularIntegralQuartic K) (Z a b B c₁ c₂ T : ℝ) : Prop :=
  ((quarticDeltaStarData.badIdeal x.val).val.absNorm:ℝ)≤Z^b ∧
  Z^a<((quarticDeltaStarData.squareDiscIdeal x.val).absNorm:ℝ) ∧
  orderProduct (fun v=>coeffOrder v (algebraMap (𝓞 K) K (quarticDeltaStarData.eval x.val)))≤B*Z ∧
  ∀ v : InfinitePlace K, c₁*T≤archLocalHeight (quarticClearedPair x) v ∧
    archLocalHeight (quarticClearedPair x) v≤c₂*T

abbrev QuarticSmallBadTailModel (K : Type) [Field K] [NumberField K]
    (Z a b B c₁ c₂ T : ℝ) :=
  {x : NonsingularIntegralQuartic K // quarticSmallBadTailCondition x Z a b B c₁ c₂ T}

def quarticSmallBadTailRel (K : Type) [Field K] [NumberField K] (Z a b B c₁ c₂ T : ℝ) :
    Setoid (QuarticSmallBadTailModel K Z a b B c₁ c₂ T) :=
  Setoid.comap (fun x=>integralQuartic x.val.val)
    (MulAction.orbitRel (globalQuarticIntegralSubgroup K) (BinaryQuartic K))

abbrev QuarticSmallBadTailOrbits (K : Type) [Field K] [NumberField K] (Z a b B c₁ c₂ T : ℝ) :=
  Quotient (quarticSmallBadTailRel K Z a b B c₁ c₂ T)

theorem quartic_smallBadTailPair_mem (hC : LocalConductorInput K) {Z a b B c₁ c₂ T : ℝ}
    (hZ : 1≤Z) (hb : b≤a/2) (x : QuarticSmallBadTailModel K Z a b B c₁ c₂ T) :
    (quarticClearedPair x.val) ∈
      {p | ((actualConductorData hC).candidateNorm (pairClass p):ℝ)<B*Z^(1-a/4) ∧
        (∃ I : NonzeroIntegralIdeal K,(I.val.absNorm:ℝ)≤Z^(b/12) ∧ contentIdeal p=(I.val:NFFractionalIdeal K)) ∧
        ∀ v : InfinitePlace K, c₁*T≤archLocalHeight p v ∧ archLocalHeight p v≤c₂*T} := by
  let I := quarticDeltaStarInvariantPair
  let c := I.integralContentOfVector x.val.val x.val.property
  have hc : c≠0 := idealOfOrders_nonzero _ ((contentOrder_cofinite
    (I.pairOfVector x.val.val x.val.property)).mono fun v h=>by simp [h])
  have h6 (v : FinitePrime K) (hv : v∉quarticDeltaStarData.exceptionalPlaces K) :
      (6:𝓞 K)∉v.asIdeal := fun h=>hv (quarticDiscriminantData.scale_exceptional_wild 314928
        (by decide) (by decide) v h)
  have hcut := I.smallBad_conductor_cutoff hC x.val.val x.val.property h6 Z a b B hZ hb
    x.property.2.2.1 x.property.1 x.property.2.1
  refine ⟨hcut,⟨⟨c,hc⟩,?_ ,(I.integralContentOfVector_coe x.val.val x.val.property).symm⟩,
    x.property.2.2.2⟩
  have h := I.smallBad_contentNorm x.val.val x.val.property (Z^b) x.property.1
  change (c.absNorm:ℝ)^12≤Z^b at h
  have hpow := Real.rpow_le_rpow (by positivity) h (show 0≤(1/12:ℝ) by norm_num)
  rw [←Real.rpow_natCast_mul (by positivity : 0≤(c.absNorm:ℝ)),←Real.rpow_mul (by linarith : 0≤Z)] at hpow
  norm_num at hpow
  simpa [div_eq_mul_inv] using hpow

theorem quarticClearedPair_fiber (x : NonsingularIntegralQuartic K) :
    integralQuartic x.val ∈ quarticInvariantFiber
      ((quarticClearedPair x).val.1/(6:K)^4) ((quarticClearedPair x).val.2/(6:K)^6) := by
  change (integralQuartic x.val).normalizedA = _ ∧ (integralQuartic x.val).normalizedB = _ ∧ _
  have h := integralQuartic_cleared_pair x.val x.property
  refine ⟨?_,?_,integralQuartic_disc_ne_zero x.val x.property⟩
  · change _ = (quarticDeltaStarInvariantPair.pairOfVector x.val x.property).val.1/(6:K)^4
    rw [h]
    simp
  · change _ = (quarticDeltaStarInvariantPair.pairOfVector x.val x.property).val.2/(6:K)^6
    rw [h]
    simp

/-- Count the actual integral orbit quotient in the small-bad-ideal
part of the large-square-divisor tail. The supplied annulus controls
the pair representatives, including pairs on either axis. -/
theorem quartic_smallBadTailOrbits_count (hC : LocalConductorInput K)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (ε a b B c₁ c₂ : ℝ)
    (he : 0<ε) (hb : 0≤b) (hba : b≤a/2) (hB : 0<B) (hc : 0<c₁) :
    ∃ M : ℝ,0≤M ∧ ∀ Z T : ℝ, 1≤Z→0<T→
      Finite (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T) ∧
      (Nat.card (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T):ℝ)≤
        M*(sample ((actualConductorData hC).family negative) h (B*Z^(1-a/4))).card *
          Z^(b*(5+1/6)+ε) := by
  obtain ⟨C₁,hC₁,hpairs⟩ := boundedInvariantPair_count hC negative h c₁ c₂ hc
  obtain ⟨C₂,hC₂,horbits⟩ := actualQuarticBadOrbits_bound (K:=K) C hf ε he
  refine ⟨C₁*C₂*B^ε,by positivity,?_⟩
  intro Z T hZ hT
  let P := BoundedInvariantPair hC (B*Z^(1-a/4)) (Z^(b/12)) c₁ c₂ T
  obtain ⟨hp,hpc⟩ := hpairs (B*Z^(1-a/4)) (Z^(b/12)) T
    (Real.one_le_rpow hZ (by positivity)) hT
  let : Fintype P := Fintype.ofFinite _
  let Ainv (p : P) := p.val.val.1/(6:K)^4
  let b' (p : P) := p.val.val.2/(6:K)^6
  let Q (p : P) := ActualQuarticBadOrbits (Ainv p) (b' p) (Z^b)
  let O := QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T
  let pair (q : O) : P :=
    ⟨quarticClearedPair q.out.val,quartic_smallBadTailPair_mem hC hZ hba q.out⟩
  let model (q : O) : ActualQuarticBadModel (Ainv (pair q)) (b' (pair q)) (Z^b) :=
    ⟨q.out.val.val,quarticClearedPair_fiber q.out.val,q.out.val.property,q.out.property.1⟩
  let encode (q : O) : Σ p, Q p := ⟨pair q,Quotient.mk _ (model q)⟩
  have hinj : Function.Injective encode := by
    intro q q' heq
    let forget (p : Σ p, Q p) : Quotient (MulAction.orbitRel (globalQuarticIntegralSubgroup K) (BinaryQuartic K)) :=
      Quotient.map (fun x=>integralQuartic x.val) (fun _ _ h=>h) p.2
    have hh := congrArg forget heq
    change Quotient.mk _ (integralQuartic q.out.val.val)=Quotient.mk _ (integralQuartic q'.out.val.val) at hh
    rw [←Quotient.out_eq q,←Quotient.out_eq q']
    exact Quotient.sound (Quotient.exact (s:=MulAction.orbitRel _ _) hh)
  -- A fiber that occurs in the encoding has the norm budget by its
  -- representative. Restrict the target to the pairs with this budget.
  let P' := {p : P // orderProduct (fun v=>coeffOrder v (scaledQuarticDisc (Ainv p) (b' p)))≤B*Z}
  have hD (q : O) : orderProduct (fun v=>coeffOrder v (scaledQuarticDisc (Ainv (pair q)) (b' (pair q))))≤B*Z := by
    rw [scaledQuarticDisc_eq q.out.val.val (quarticClearedPair_fiber q.out.val)]
    exact q.out.property.2.2.1
  let enc (q : O) : Σ p : P',Q p.val := ⟨⟨pair q,hD q⟩,Quotient.mk _ (model q)⟩
  have hi : Function.Injective enc := by
    intro q q' heq
    exact hinj (congrArg (fun p : Σ p : P',Q p.val => (⟨p.1.val,p.2⟩ : Σ p,Q p)) heq)
  let : Fintype P' := Fintype.ofFinite _
  have hQ (p : P') := horbits (Ainv p.val) (b' p.val) (Z^b) (B*Z) (by positivity) p.property
  let (p : P') : Fintype (Q p.val) := @Fintype.ofFinite _ (hQ p).1
  refine ⟨Finite.of_injective enc hi,?_⟩
  have hle := Nat.card_le_card_of_injective enc hi
  rw [Nat.card_eq_fintype_card (α:=Σ p : P',Q p.val),Fintype.card_sigma] at hle
  have hcard : (Fintype.card P':ℝ)≤(Nat.card P:ℝ) := by
    rw [Nat.card_eq_fintype_card (α:=P)]
    exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hz : 0<Z := by linarith
  let N := ((sample ((actualConductorData hC).family negative) h (B*Z^(1-a/4))).card:ℝ)
  calc
    _ ≤ ∑ p : P',(Fintype.card (Q p.val):ℝ) := by exact_mod_cast hle
    _ ≤ ∑ _ : P',C₂*(Z^b)^5*(B*Z)^ε := Finset.sum_le_sum fun p _=>by
      rw [←Nat.card_eq_fintype_card]
      exact (hQ p).2
    _ = (Fintype.card P':ℝ)*(C₂*(Z^b)^5*(B*Z)^ε) := by simp
    _ ≤ (C₁*N*(Z^(b/12))^2)*(C₂*(Z^b)^5*(B*Z)^ε) :=
      mul_le_mul_of_nonneg_right (hcard.trans hpc) (by positivity)
    _ = C₁*C₂*B^ε*N*Z^(b*(5+1/6)+ε) := by
      rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,Real.mul_rpow hB.le hz.le]
      norm_num
      rw [show b*(31/6)+ε=b/12*2+b*5+ε by ring,Real.rpow_add hz,Real.rpow_add hz]
      ring


/-- H prop:ar189, the orbit-count part. This bound concerns genuinely
distinct projective integral orbits even before solubility or exact
Selmer order is imposed. -/
theorem quartic_smallBadTailOrbits_powerSaving
    (hBW : BarroeroWidmerInput) (hA : OpenAITheoremAForFixedExtension K)
    (hC : LocalConductorInput K) (hS : LocalConductorStability hC) (hP : PotentiallyMultiplicativeInput hC)
    (negative : IsoClass K→Bool) (h : FiniteCutoffs ((actualConductorData hC).family negative))
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (a b B c₁ c₂ : ℝ)
    (ha : 0<a) (ha' : a<1/4) (hb : 0≤b) (hba : b≤a/2)
    (hsave : b*(5+1/6)<(5/6:ℝ)*a/8) (hB : 0<B) (hc : 0<c₁) :
    ∃ M Z₀ η : ℝ,0≤M ∧ 2≤Z₀ ∧ 0<η ∧ η<5/6 ∧ ∀ Z≥Z₀, ∀ T>0,
      Finite (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T) ∧
      (Nat.card (QuarticSmallBadTailOrbits K Z a b B c₁ c₂ T):ℝ)≤M*Z^(5/6-η) := by
  let ε := (5/6:ℝ)*a/16
  have he : 0<ε := by dsimp [ε]; positivity
  obtain ⟨M,hM,hbound⟩ := quartic_smallBadTailOrbits_count hC negative h C hf ε a b B c₁ c₂
    he hb hba hB hc
  obtain ⟨δ,hδ,hden⟩ := actualUnweightedDenominator hBW hA hC hS hP negative h
  have hpos := centralCountConstant_positive hC hS
  have hden' := (denominator_equiv hpos hδ hden).isBigO
  obtain ⟨D,hD,hcount⟩ := hden'.exists_nonneg
  have hT : Tendsto (fun Z : ℝ=>B*Z^(1-a/4)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0<1-a/4)).const_mul_atTop hB
  have hh := hT.eventually hcount.bound
  obtain ⟨Z₀,hZ₀⟩ := eventually_atTop.mp hh
  let η := (5/6:ℝ)*a/4-b*(5+1/6)-ε
  have hη : 0<η := by dsimp [η,ε]; nlinarith
  have hη' : η<5/6 := by dsimp [η,ε]; nlinarith
  refine ⟨M*D*centralCountConstant hC*B^(5/6:ℝ),max 2 Z₀,η,by positivity,
    le_max_left _ _,hη,hη',?_⟩
  intro Z hZ T hT'
  have hz : 1≤Z := by linarith [le_max_left (2:ℝ) Z₀]
  obtain ⟨hfin,hcnt⟩ := hbound Z T hz hT'
  refine ⟨hfin,hcnt.trans ?_⟩
  have hd := hZ₀ Z ((le_max_right _ _).trans hZ)
  change ‖((sample ((actualConductorData hC).family negative) h (B*Z^(1-a/4))).card:ℝ)‖ ≤
    D*‖centralCountConstant hC*(B*Z^(1-a/4))^(5/6:ℝ)‖ at hd
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hd
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hM) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hB.le (by positivity),←Real.rpow_mul (by linarith : 0≤Z)]
  dsimp [η]
  rw [show (5/6:ℝ)-((5/6:ℝ)*a/4-b*(5+1/6)-ε) =
      (1-a/4)*(5/6)+(b*(5+1/6)+ε) by ring]
  simp only [Real.rpow_add (by linarith : 0<Z)]
  ring

end SelmerRank
