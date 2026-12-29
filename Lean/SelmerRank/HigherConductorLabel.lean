import SelmerRank.HigherActualLabels
import SelmerRank.CubicConductorLabels

/-! Local conductor and primitive residue information from a
scaled invariant pair. The fixed denominator may vary by level. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField Set
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {n e : ℕ} {D : HomogeneousDiscriminant n e}
    (I : IntegralInvariantDiscriminant D) (b : ℕ) (hb : b ≠ 0)
    (a : IntegralContent K) (v : FinitePrime K)
local notation "A" => LocalIntegers v
local notation "F" => LocalField v
/-- The local dilation removes both the fixed denominator in the
invariants and the prescribed content of the short Weierstrass equation. -/
def conductorScale : F := b * localUniformizerPow v (contentAt a v).toNat

include hb in
theorem conductorScale_val :
    localValuation v (conductorScale b a v) =
      residueThreshold (localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat) := by
  rw [conductorScale,map_mul,localUniformizerPow_value,
    show localValuation v (b:F) = residueThreshold (localNatOrder v (b:LocalIntegers v)) from
      localNatOrder_natCast_val v b hb,residueThreshold_mul]

def conductorPair (x : Fin (n+1) → A) (p : A × A) : Prop :=
  ((I.evalA x : A) : F) = conductorScale b a v ^ 4 * (p.1 : F) ∧
  ((I.evalB x : A) : F) = conductorScale b a v ^ 6 * (p.2 : F)

theorem conductorPair_delta {x : Fin (n+1) → A} {p : A × A}
    (h : conductorPair I b a v x p) :
    ((D.eval x : A) : F) = conductorScale b a v ^ 12 * (localDiscriminant v p : F) := by
  rw [I.eval_formula,localDiscriminant,localForm]
  change (LocalIntegers v).subtype (-16*(4*I.evalA x^3 +
    27*I.evalB x^2)) = conductorScale b a v ^ 12 *
      (LocalIntegers v).subtype (-16*(4*p.1^3 + 27*p.2^2))
  simp only [map_mul,map_add,map_neg,map_ofNat,map_pow]
  change -(16:F) * (4 * ((I.evalA x : A) : F)^3 + 27 * ((I.evalB x : A) : F)^2) = _
  rw [h.1,h.2]
  ring!

include hb in
theorem conductorPair_order {x : Fin (n+1) → A} {p : A × A}
    (h : conductorPair I b a v x p) (hx : D.eval x ≠ 0) (hp : p ∈ localGoodPair v) :
    localNatOrder v (D.eval x) =
      12 * (localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat) + localNatOrder v (localDiscriminant v p) := by
  apply residueThreshold_injective
  rw [←localNatOrder_val v _ hx,conductorPair_delta I b a v h,map_mul,map_pow,
    conductorScale_val b hb,localNatOrder_val v _ (localDisc_nonzero v p hp.2),
    residueThreshold_pow,residueThreshold_mul]

include hb in
theorem conductorPair_congruent {x y : Fin (n+1) → A} {p q : A × A}
    (hx : conductorPair I b a v x p) (hy : conductorPair I b a v y q)
    (m j : ℕ) (hm : j + 6 * (localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat) ≤ m)
    (he : localVectorCongruent v x y m) :
    localPairCongruent v j p q := by
  let d := localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat
  have hv : (fun i => Ideal.Quotient.mk (localResidueIdeal v m) (x i)) =
      fun i => Ideal.Quotient.mk (localResidueIdeal v m) (y i) :=
    funext fun i => Ideal.Quotient.eq.mpr (he i)
  have h₁ : I.evalA x - I.evalA y ∈ localResidueIdeal v m := by
    rw [←Ideal.Quotient.eq,I.evalA_map,I.evalA_map,hv]
  have h₂ : I.evalB x - I.evalB y ∈ localResidueIdeal v m := by
    rw [←Ideal.Quotient.eq,I.evalB_map,I.evalB_map,hv]
  change localValuation v (((I.evalA x : A) : F) -
    ((I.evalA y : A) : F)) ≤ residueThreshold m at h₁
  rw [hx.1,hy.1,←mul_sub,map_mul,map_pow,
    conductorScale_val b hb,residueThreshold_pow] at h₁
  change localValuation v (((I.evalB x : A) : F) -
    ((I.evalB y : A) : F)) ≤ residueThreshold m at h₂
  rw [hx.2,hy.2,←mul_sub,map_mul,map_pow,
    conductorScale_val b hb,residueThreshold_pow] at h₂
  constructor
  · rw [mem_localResidueIdeal,←mul_le_mul_iff_right₀
      (show 0 < residueThreshold (4*d) from WithZero.exp_pos),residueThreshold_mul]
    exact h₁.trans (residueThreshold_antitone (by unfold d; omega))
  · rw [mem_localResidueIdeal,←mul_le_mul_iff_right₀
      (show 0 < residueThreshold (6*d) from WithZero.exp_pos),residueThreshold_mul]
    exact h₂.trans (residueThreshold_antitone (by unfold d; omega))

include hb in
theorem conductorPair_exists (x : Fin (n+1) → A)
    (hx : D.eval x ≠ 0) (hc : content I v (localNatOrder v (b:LocalIntegers v)+(contentAt a v).toNat) x) :
    ∃ p ∈ localGoodPair v, conductorPair I b a v x p := by
  let d := localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat
  let z := conductorScale b a v
  have hz : localValuation v z = residueThreshold d := conductorScale_val b hb a v
  have hn : z ≠ 0 := fun h => by rw [h,map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
  have hex (b : A) (i : ℕ) (hb : b ∈ localResidueIdeal v (i*d)) :
      ∃ u : A, (b:F) = z^i*(u:F) := by
    have h : (b:F)/z^i ∈ LocalIntegers v := by
      change localValuation v ((b:F)/z^i) ≤ 1
      rw [map_div₀,map_pow,hz,residueThreshold_pow,
        div_le_iff₀ (show 0 < residueThreshold (i*d) from WithZero.exp_pos),one_mul]
      exact hb
    exact ⟨⟨_,h⟩,(mul_div_cancel₀ _ (pow_ne_zero i hn)).symm⟩
  obtain ⟨u,hu⟩ := hex _ 4 hc.1.1
  obtain ⟨w,hw⟩ := hex _ 6 hc.1.2
  let p := (u,w)
  have hp : conductorPair I b a v x p := ⟨hu,hw⟩
  refine ⟨p,⟨?_,?_⟩,hp⟩
  · apply not_and_or.mp
    rintro ⟨h₁,h₂⟩
    apply hc.2
    constructor
    · rw [mem_localResidueIdeal,hu,map_mul,map_pow,hz,residueThreshold_pow,
        Nat.mul_add _ d 1,Nat.mul_one,←residueThreshold_mul _ _]
      exact mul_le_mul' le_rfl h₁
    · rw [mem_localResidueIdeal,hw,map_mul,map_pow,hz,residueThreshold_pow,
        Nat.mul_add _ d 1,Nat.mul_one,←residueThreshold_mul _ _]
      exact mul_le_mul' le_rfl h₂
  · intro hh
    have he := conductorPair_delta I b a v hp
    rw [localDiscriminant,hh,mul_zero,ZeroMemClass.coe_zero,mul_zero] at he
    exact hx (Subtype.ext he)

include hb in
theorem conductorPair_low (hC : LocalConductorInput K)
    {x : Fin (n+1) → A} {p : A × A}
    (h : conductorPair I b a v x p) (hx : D.eval x ≠ 0)
    (hp : p ∈ localGoodPair v) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hν : localNatOrder v (D.eval x) ≤ 1) :
    localQuotientOrder hC v p = 0 := by
  have he := conductorPair_order I b hb a v h hx hp
  have hd : localNatOrder v (localDiscriminant v p) = localNatOrder v (localForm v p) := by
    obtain ⟨_,_,h16⟩ := tameInvariant_unit v hv
    apply residueThreshold_injective
    rw [←localNatOrder_val v _ hp.2,←localNatOrder_val v _ (localDisc_nonzero v p hp.2)]
    change localValuation v (-(16:F) * (localForm v p:F)) = _
    rw [map_mul,h16,one_mul]
  rw [localQuotientOrder,localConductor_tame_primitive hC v p hv hp.1 hp.2,localResidueIdeal_iff]
  split_ifs <;> omega

abbrev ConductorLabel (v : FinitePrime K) (c : ℕ) :=
  Σ j : ℕ, Fin (n+1) → LocalIntegers v ⧸ localResidueIdeal v (c*(1+j))

def conductorLabel (D : HomogeneousDiscriminant n e) (v : FinitePrime K) (c : ℕ) (x : Fin (n+1) → LocalIntegers v) :
    ConductorLabel (n:=n) v c :=
  let j := localNatOrder v (D.eval x)
  ⟨j,localVectorResidue v (n+1) (c*(1+j)) x⟩

variable (hC : LocalConductorInput K) (hS : LocalConductorStability hC)
    (hP : PotentiallyMultiplicativeInput hC)

variable (c : ℕ) (hc : CubicPoint.cubicConductorPrecision hC hS hP ≤ c)
include hb hc in
theorem conductorLabel_data {x y : Fin (n+1) → A} {p q : A × A}
    (hx : D.eval x ≠ 0) (hy : D.eval y ≠ 0)
    (hp : p ∈ localGoodPair v) (hq : q ∈ localGoodPair v)
    (hex : conductorPair I b a v x p) (hey : conductorPair I b a v y q)
    (hl : conductorLabel D v c x = conductorLabel D v c y) :
    localDiscConductorData hC v p = localDiscConductorData hC v q ∧
      localPairResidue v c p = localPairResidue v c q := by
  have hν : localNatOrder v (D.eval x) =
      localNatOrder v (D.eval y) := congrArg Sigma.fst hl
  have hxy : localVectorCongruent v x y (c*(1+localNatOrder v (D.eval x))) := by
    unfold conductorLabel at hl
    dsimp only at hl
    rw [←hν] at hl
    have he := (Sigma.mk.inj hl).2
    exact fun i => Ideal.Quotient.eq.mp (congrFun (eq_of_heq he) i)
  have hd := conductorPair_order I b hb a v hex hx hp
  have hd' := conductorPair_order I b hb a v hey hy hq
  have h1 : 1 ≤ c := le_trans (by decide : 1 ≤ 6) ((CubicPoint.cubicConductorPrecision_ge hC hS hP).trans hc)
  have hpair : localPairCongruent v c p q := by
    apply conductorPair_congruent I b hb a v hex hey _ _ _ hxy
    rw [Nat.mul_add c 1,Nat.mul_one]
    apply Nat.add_le_add_left
    exact (show 6 * (localNatOrder v (b:LocalIntegers v) + (contentAt a v).toNat) ≤
      localNatOrder v (D.eval x) by omega).trans
        (Nat.le_mul_of_pos_left _ h1)
  refine ⟨Prod.ext ?_ ?_,(localPairCongruent_iff v c p q).mp hpair⟩
  · exact Nat.add_left_cancel (hd.symm.trans (hν.trans hd'))
  · by_cases hv : v ∈ wildPlaces K
    · have hle := (Finset.le_sup (f:=fun w => (uniformPrimitiveConductorPrecision hC hS hP w).choose)
        hv).trans ((le_max_right 6 _).trans hc)
      exact (uniformPrimitiveConductorPrecision hC hS hP v).choose_spec p q hp.1 hq.1 hp.2 hq.2
        (localPairCongruent_mono hle hpair)
    · exact primitive_tame_conductor_precision hC v (by simpa using hv) p q hp.1 hq.1 hp.2 hq.2
        (localPairCongruent_mono h1 hpair)


def conductorLabelRealizes (l : ConductorLabel (n:=n) v c) (p : A × A) : Prop :=
  ∃ x : Fin (n+1) → A, D.eval x ≠ 0 ∧ p ∈ localGoodPair v ∧
    conductorPair I b a v x p ∧ conductorLabel D v c x = l

/-- Only the residue and the two local orders of this representative are used. -/
def conductorRepresentative (l : ConductorLabel (n:=n) v c) : A × A :=
  if h : ∃ p, conductorLabelRealizes I b a v c l p then h.choose else 0

def conductorData (l : ConductorLabel (n:=n) v c) : ℕ × ℕ :=
  localDiscConductorData hC v (conductorRepresentative I b a v c l)

def conductorResidue (l : ConductorLabel (n:=n) v c) : LocalResiduePair v c :=
  localPairResidue v c (conductorRepresentative I b a v c l)

def conductorOrder (l : ConductorLabel (n:=n) v c) : ℕ :=
  (conductorData I b a v hC c l).1 - (conductorData I b a v hC c l).2

def conductorNorm (l : Labels K (n+1) c) : ℝ :=
  ∏ w : l.1, primeNorm w.val ^ conductorOrder I b a w.val hC c (l.2 w)

def conductorParameter (X : ℝ) (l : Labels K (n+1) c) : ℝ :=
  (excessNorm a)^12 * (X * conductorNorm I b a hC c l)

include hb hc in
theorem conductorData_eq {x : Fin (n+1) → A} {p : A × A}
    (hx : D.eval x ≠ 0)
    (hp : p ∈ localGoodPair v) (he : conductorPair I b a v x p) :
    conductorData I b a v hC c (conductorLabel D v c x) = localDiscConductorData hC v p ∧
    conductorResidue I b a v c (conductorLabel D v c x) = localPairResidue v c p := by
  have h : ∃ p, conductorLabelRealizes I b a v c (conductorLabel D v c x) p :=
    ⟨p,x,hx,hp,he,rfl⟩
  unfold conductorData conductorResidue
  rw [conductorRepresentative,dite_eq_left h]
  obtain ⟨y,hy,hq,hey,hl⟩ := h.choose_spec
  exact conductorLabel_data I b hb a v hC hS hP c hc hy hx hq hp hey he hl

include hb hc in
theorem conductorNorm_selected (y : AdelicVectors K (n+1)) (J : Finset (FinitePrime K))
    (p : FiniteLocalSpace K)
    (h : ∀ w ∈ J, D.eval (y w) ≠ 0 ∧ p w ∈ localGoodPair w ∧
      conductorPair I b a w (y w) (p w)) :
    conductorNorm I b a hC c (labels D c y J) =
      ∏ w ∈ J, primeNorm w ^ localQuotientOrder hC w (p w) := by
  rw [←Finset.prod_attach J (fun w => primeNorm w ^ localQuotientOrder hC w (p w))]
  change (∏ w : J, primeNorm w.val ^ conductorOrder I b a w.val hC c
    (conductorLabel D w.val c (y w.val))) = _
  apply Finset.prod_congr rfl
  intro w _
  obtain ⟨hn,hp,he⟩ := h w.val w.property
  rw [conductorOrder,(conductorData_eq I b hb a w.val hC hS hP c hc hn hp he).1]
  rfl

include hb hc in
theorem labels_data {y z : AdelicVectors K (n+1)} (J : Finset (FinitePrime K))
    {p q : FiniteLocalSpace K}
    (hy : ∀ w ∈ J, D.eval (y w) ≠ 0 ∧ p w ∈ localGoodPair w ∧
      conductorPair I b a w (y w) (p w))
    (hz : ∀ w ∈ J, D.eval (z w) ≠ 0 ∧ q w ∈ localGoodPair w ∧
      conductorPair I b a w (z w) (q w))
    (hl : labels D c y J = labels D c z J) :
    ∀ w ∈ J, localDiscConductorData hC w (p w) = localDiscConductorData hC w (q w) ∧
      localPairResidue w c (p w) = localPairResidue w c (q w) := by
  intro w hw
  obtain ⟨hn,hp,he⟩ := hy w hw
  obtain ⟨hn',hq,he'⟩ := hz w hw
  exact conductorLabel_data I b hb a w hC hS hP c hc hn hn' hp hq he he'
    (congrFun (eq_of_heq (Sigma.mk.inj hl).2) ⟨w,hw⟩)

include hb in
theorem conductorPair_unselected (S : Finset (FinitePrime K))
    (hExc : wildPlaces K ⊆ S) (y : AdelicVectors K (n+1))
    (hy : RegularVector D y) (p : FiniteLocalSpace K) (hp : ∀ w, p w ∈ localGoodPair w)
    (he : ∀ w, conductorPair I b a w (y w) (p w))
    (hv : v ∉ S ∪ D.activePrimes S y) :
    localQuotientVector hC p v = 0 := by
  have hs : v ∉ S := fun ht => hv (Finset.mem_union_left _ ht)
  have h6 : (6:𝓞 K) ∉ v.asIdeal := fun ht =>
    hs (hExc ((mem_wildPlaces v).mpr ht))
  apply conductorPair_low I b hb a v hC (he v) (hy.1 v) (hp v) h6
  by_contra! hν
  exact hv (Finset.mem_union_right _ ((D.activePrimes_mem S y hy.2 v).mpr
    ⟨(localResidueIdeal_iff v 2 _).mpr (.inr hν),hs⟩))

include hb hc in
theorem conductorNorm_full (S : Finset (FinitePrime K))
    (hExc : wildPlaces K ⊆ S) (y : AdelicVectors K (n+1))
    (hy : RegularVector D y) (p : FiniteLocalSpace K) (hp : ∀ w, p w ∈ localGoodPair w)
    (he : ∀ w, conductorPair I b a w (y w) (p w)) :
    conductorNorm I b a hC c (labels D c y (S ∪ D.activePrimes S y)) =
      orderProduct (fun w => (localQuotientVector hC p w : ℤ)) := by
  let J := S ∪ D.activePrimes S y
  rw [conductorNorm_selected I b hb a hC hS hP c hc y J p (fun w _ => ⟨hy.1 w,hp w,he w⟩),
    orderProduct_eq_prod _ J (fun w hw => by
      rw [conductorPair_unselected I b hb a w hC S hExc y hy p hp he hw,Int.ofNat_zero])]
  simp only [zpow_natCast,localQuotientVector,J]

include hb hc in
theorem conductorParameter_index (X : ℝ) (S : Finset (FinitePrime K))
    (hExc : wildPlaces K ⊆ S) (y : AdelicVectors K (n+1))
    (hy : RegularVector D y) (p : FiniteLocalSpace K) (i : PositiveSieveIndex K)
    (he : ∀ w, conductorPair I b a w (y w) (p w)) (hi : p ∈ quotientIndexEvent hC i) :
    conductorParameter I b a hC c X (labels D c y
        (S ∪ D.activePrimes S y)) =
      (excessNorm a)^12 * (X * positiveQuotientNorm i) := by
  obtain ⟨hp,hp'⟩ := (quotientIndexEvent_iff hC i p).mp hi
  rw [conductorParameter,conductorNorm_full I b hb a hC hS hP c hc S hExc y hy p hp he,
    positiveQuotientNorm_orderProduct,hp']

end SelmerRank.HigherRecord
