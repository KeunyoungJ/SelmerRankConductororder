import SelmerRank.HigherFiberLocal
import SelmerRank.HigherFiberCosets

/-! Count the integral beta orbits over a single pair by first fixing
a rational orbit and the support of the bad ideal. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField MulAction
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {G X J : Type} [Group G] [MulAction G X]

def modelRel (G : Type) [Group G] [MulAction G X] (P : X → Prop) : Setoid {x // P x} :=
  Setoid.comap Subtype.val (orbitRel G X)

abbrev modelOrbits (G : Type) [Group G] [MulAction G X] (P : X → Prop) :=
  Quotient (modelRel G P)

theorem orbit_partition (Γ : Subgroup G) (P : X → Prop)
    (tag : ∀ x, P x → J) [Finite J] (R A : ℝ) (hA : 0 ≤ A)
    (hr : Finite (modelOrbits G P) ∧ (Nat.card (modelOrbits G P):ℝ) ≤ R)
    (h : ∀ x, ∀ hx : P x, ∀ j : J, tag x hx = j →
      let Q := fun y => ∃ hy : P y, tag y hy = j
      Finite (IntegralOrbitQuotient Γ x Q) ∧ (Nat.card (IntegralOrbitQuotient Γ x Q):ℝ) ≤ A) :
    Finite (modelOrbits Γ P) ∧
      (Nat.card (modelOrbits Γ P):ℝ) ≤ R * (Nat.card J:ℝ) * A := by
  let I := modelOrbits Γ P
  let T := modelOrbits G P × J
  let f : I → T := fun a => ⟨Quotient.mk _ a.out,tag a.out.val a.out.property⟩
  have hf (t : T) : Finite {a // f a = t} ∧ (Nat.card {a // f a = t}:ℝ) ≤ A := by
    by_cases ht : Nonempty {a // f a = t}
    · let x := ht.some.val.out
      have ex : Quotient.mk (modelRel G P) x = t.1 := congrArg Prod.fst ht.some.property
      let Q := fun y => ∃ hy : P y, tag y hy = t.2
      let w (a : {a // f a = t}) : IntegralOrbitPoint (G:=G) x.val Q :=
        ⟨a.val.out.val,by
          have he : Quotient.mk (modelRel G P) a.val.out = Quotient.mk _ x :=
            (congrArg Prod.fst a.property).trans ex.symm
          exact Quotient.exact he,
          ⟨a.val.out.property,congrArg Prod.snd a.property⟩⟩
      let b := fun a => Quotient.mk (integralOrbitSetoid Γ x.val Q) (w a)
      have hi : Function.Injective b := by
        intro a a' he
        apply Subtype.ext
        rw [←Quotient.out_eq a.val,←Quotient.out_eq a'.val]
        have hd := Quotient.exact he
        change a.val.out.val ∈ MulAction.orbit Γ a'.val.out.val at hd
        exact Quotient.sound hd
      obtain ⟨hfin,hcard⟩ := h x.val x.property t.2 (congrArg Prod.snd ht.some.property)
      let := hfin
      exact ⟨Finite.of_injective b hi,(Nat.cast_le.mpr (Nat.card_le_card_of_injective b hi)).trans hcard⟩
    · let : IsEmpty {a // f a = t} := not_nonempty_iff.mp ht
      exact ⟨inferInstance,by simpa using hA⟩
  let := hr.1
  let : Fintype T := Fintype.ofFinite _
  let (t : T) := (hf t).1
  refine ⟨Finite.of_equiv _ (Equiv.sigmaFiberEquiv f),?_⟩
  calc
    _ = ∑ t : T, (Nat.card {a // f a = t}:ℝ) := by
      rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
    _ ≤ ∑ _ : T, A := Finset.sum_le_sum fun t _ => (hf t).2
    _ = (Nat.card (modelOrbits G P):ℝ) * (Nat.card J:ℝ) * A := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.card_prod,Nat.cast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 (by positivity))
      hA


open HomogeneousDiscriminant

variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e)

theorem badIdeal_eq (z w : Fin (n+1) → 𝓞 K) (h : D.eval z = D.eval w)
    (hs : idealPrimeSupport (D.badIdeal z) = idealPrimeSupport (D.badIdeal w)) :
    D.badIdeal z = D.badIdeal w := by
  apply idealPrimeMultiplicity_injective
  funext v
  have hv (y : Fin (n+1) → 𝓞 K) : v ∈ idealPrimeSupport (D.badIdeal y) ↔
      0 < D.badOrder y v := by
    rw [mem_idealPrimeSupport,D.badIdeal_multiplicity,Nat.pos_iff_ne_zero]
  rw [D.badIdeal_multiplicity,D.badIdeal_multiplicity]
  by_cases hp : v ∈ idealPrimeSupport (D.badIdeal z)
  · have hz := D.badOrder_pos z v ((hv z).mp hp)
    have hw := D.badOrder_pos w v ((hv w).mp (hs ▸ hp))
    rw [badOrder,ite_eq_left hz,badOrder,ite_eq_left hw,h]
  · have hz := mt (hv z).mpr hp
    have hw := mt (hv w).mpr (hs ▸ hp)
    omega

theorem orbit_support_bound (Γ : Subgroup G) (P : X → Prop)
    (d : 𝓞 K) (z : ∀ x, P x → Fin (n+1) → 𝓞 K)
    (hz : ∀ x hx, D.eval (z x hx) = d)
    (R A B Z ε : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (he : 0 < ε)
    (hsub : ∀ H : Finset (FinitePrime K), (2:ℝ)^H.card ≤ B * (primeSetNorm H)^ε)
    (hZ : orderProduct (fun v => coeffOrder v (algebraMap (𝓞 K) K d)) ≤ Z)
    (hr : Finite (modelOrbits G P) ∧ (Nat.card (modelOrbits G P):ℝ) ≤ R)
    (h : ∀ x, ∀ hx : P x, ∀ Q : X → Prop, (∀ y, Q y → ∃ hy : P y,
      D.badIdeal (z y hy) = D.badIdeal (z x hx)) →
      Finite (IntegralOrbitQuotient Γ x Q) ∧ (Nat.card (IntegralOrbitQuotient Γ x Q):ℝ) ≤ A) :
    Finite (modelOrbits Γ P) ∧ (Nat.card (modelOrbits Γ P):ℝ) ≤ R * (B * Z^ε) * A := by
  let H := coeffSupport (algebraMap (𝓞 K) K d)
  let tag (x : X) (hx : P x) : ↥H.powerset :=
    ⟨idealPrimeSupport (D.badIdeal (z x hx)),Finset.mem_powerset.mpr (by
      unfold H
      rw [←hz x hx]
      exact bad_support (D:=D) _)⟩
  have hH : primeSetNorm H ≤ Z := (support_norm d).trans hZ
  have hcard : (Nat.card ↥H.powerset:ℝ) ≤ B * Z^ε := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact (hsub H).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (primeSetNorm_pos H).le hH he.le) hB.le)
  obtain ⟨hf,hc⟩ := orbit_partition Γ P tag R A hA hr (by
    intro x hx j hj
    apply h x hx
    rintro y ⟨hy,hy'⟩
    exact ⟨hy,badIdeal_eq D _ _ ((hz y hy).trans (hz x hx).symm)
      (congrArg Subtype.val (hy'.trans hj.symm))⟩)
  exact ⟨hf,hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcard ((Nat.cast_nonneg _).trans hr.2)) hA)⟩

end SelmerRank.HigherRecord
