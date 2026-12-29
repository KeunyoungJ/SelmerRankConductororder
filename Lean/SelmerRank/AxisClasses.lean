import SelmerRank.MomentKey

set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Finiteness of the power Selmer group for finite S and positive n.
`powerSelmerFiniteness_proved` supplies this form of Stoll's theorem. -/
def PowerSelmerFiniteness (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (S : Set (FinitePrime K)) (n : ℕ), S.Finite → 0 < n →
    Finite (selmerGroup (K := K) (S := S) (n := n))

theorem PowerSelmerFiniteness.square (h : PowerSelmerFiniteness K) :
    SquareSelmerFiniteness K :=
  fun S hS => h S 2 hS (by decide)

abbrev PowerClasses (K : Type) [Field K] (n : ℕ) :=
  Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range

def powerClass (n : ℕ) : Kˣ →* PowerClasses K n :=
  QuotientGroup.mk' _

theorem valuation_mod_eq_one_iff (n : ℕ) (v : FinitePrime K) (d : Kˣ) :
    v.valuationOfNeZeroMod n (powerClass n d) = 1 ↔ (n : ℤ) ∣ ordPrime K v d := by
  change (Int.quotientZMultiplesNatEquivZMod n).toMultiplicative
    (Multiplicative.ofAdd (QuotientAddGroup.mk
      (s := AddSubgroup.zmultiples (n : ℤ))
      (Multiplicative.toAdd (v.valuationOfNeZero d)))) = 1 ↔ _
  rw [← map_one (Int.quotientZMultiplesNatEquivZMod n).toMultiplicative,
    MulEquiv.apply_eq_iff_eq]
  change QuotientAddGroup.mk (s := AddSubgroup.zmultiples (n : ℤ))
    (Multiplicative.toAdd (v.valuationOfNeZero d)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  simp [Int.mem_zmultiples_iff, ordPrime]

/-- True denotes A = 0 (j = 0); false denotes B = 0 (j = 1728). -/
def OnAxis (b : Bool) (E : IsoClass K) : Prop :=
  if b then E.out.val.1 = 0 else E.out.val.2 = 0

def axisPower (b : Bool) : ℕ := if b then 6 else 4

theorem axisPower_pos (b : Bool) : 0 < axisPower b := by cases b <;> decide

omit [NumberField K] in
theorem regularClass_out (E : IsoClass K) :
    regularClass E = true ↔ E.out.val.1 ≠ 0 ∧ E.out.val.2 ≠ 0 := by
  conv_lhs => rw [← Quotient.out_eq E]
  change decide (E.out.val.1 ≠ 0 ∧ E.out.val.2 ≠ 0) = true ↔ _
  simp

omit [NumberField K] in
theorem axis_partition (E : IsoClass K) :
    regularClass E = false ↔ OnAxis true E ∨ OnAxis false E := by
  rw [← Bool.not_eq_true, regularClass_out]
  simp [OnAxis]
  tauto

omit [NumberField K] in
theorem axis_disjoint (E : IsoClass K) :
    ¬ (OnAxis true E ∧ OnAxis false E) := by
  rintro ⟨ha,hb⟩
  have hp := E.out.property
  have ha' : E.out.val.1 = 0 := ha
  have hb' : E.out.val.2 = 0 := hb
  simp [ha',hb'] at hp

def axisCoeff (b : Bool) (E : {E : IsoClass K // OnAxis b E}) : Kˣ :=
  Units.mk0 (if b then E.val.out.val.2 else E.val.out.val.1) (by
    intro h
    have hp := E.val.out.property
    have he := E.property
    cases b <;> simp [OnAxis] at he h <;> simp [he,h] at hp)

def axisCode (b : Bool) (E : {E : IsoClass K // OnAxis b E}) :
    PowerClasses K (axisPower b) :=
  powerClass _ (axisCoeff b E)

omit [NumberField K] in
theorem axisCode_injective (b : Bool) :
    Function.Injective (axisCode (K := K) b) := by
  intro E F h
  obtain ⟨z,hz,hd⟩ := (QuotientGroup.mk'_eq_mk'
    (N := (powMonoidHom (axisPower b) : Kˣ →* Kˣ).range)).mp h
  obtain ⟨u,rfl⟩ := hz
  apply Subtype.ext
  rw [← Quotient.out_eq E.val, ← Quotient.out_eq F.val]
  apply Quotient.sound
  have he := E.property
  have hf := F.property
  have hval := congrArg (fun x : Kˣ => (x : K)) hd
  cases b
  · refine ⟨u,?_,?_⟩
    · simpa [axisCoeff, axisPower, powMonoidHom_apply, mul_comm] using hval.symm
    · simp [OnAxis] at he hf
      simp [he,hf]
  · refine ⟨u,?_,?_⟩
    · simp [OnAxis] at he hf
      simp [he,hf]
    · simpa [axisCoeff, axisPower, powMonoidHom_apply, mul_comm] using hval.symm

theorem axisCode_mem (b : Bool) (E : {E : IsoClass K // OnAxis b E})
    (S : Finset (FinitePrime K)) (hS : tameAdditiveSet E.val ∪ wildPlaces K ⊆ S) :
    axisCode b E ∈ selmerGroup (K := K) (S := (S : Set (FinitePrime K))) (n := axisPower b) := by
  intro v hv
  apply (valuation_mod_eq_one_iff _ v _).mpr
  have hzero : primitiveMin v E.val = 0 := by
    by_contra hh
    apply hv
    by_cases hw : v ∈ wildPlaces K
    · exact hS (Finset.mem_union_right _ hw)
    · exact hS (Finset.mem_union_left _
        ((mem_tameAdditiveSet _ _).mpr ⟨fun h => hw ((mem_wildPlaces _).mpr h),hh⟩))
  have hmin : weightedOrder v E.val.out % 12 = 0 := by
    conv_lhs => change primitiveMin v (Quotient.mk _ E.val.out)
    rwa [Quotient.out_eq]
  have he := E.property
  cases b
  · have ha : E.val.out.val.1 ≠ 0 := (axisCoeff false E).ne_zero
    simp only [weightedOrder, OnAxis, Bool.false_eq_true, ite_false] at he hmin
    rw [ite_eq_right ha, ite_eq_left he] at hmin
    change (4 : ℤ) ∣ ordPrime K v (axisCoeff false E)
    have hh : coeffOrder v E.val.out.val.1 = ordPrime K v (axisCoeff false E) := by
      simp [coeffOrder, ha, axisCoeff]
    rw [hh] at hmin
    omega
  · have hb : E.val.out.val.2 ≠ 0 := (axisCoeff true E).ne_zero
    simp only [OnAxis, ite_true] at he
    rw [weightedOrder, ite_eq_left he] at hmin
    change (6 : ℤ) ∣ ordPrime K v (axisCoeff true E)
    have hh : coeffOrder v E.val.out.val.2 = ordPrime K v (axisCoeff true E) := by
      simp [coeffOrder, hb, axisCoeff]
    rw [hh] at hmin
    omega

theorem axis_fiber_card_le (hfin : PowerSelmerFiniteness K) (b : Bool)
    (T : Finset (IsoClass K)) (S : Finset (FinitePrime K))
    (haxis : ∀ E ∈ T, OnAxis b E)
    (hs : ∀ E ∈ T, tameAdditiveSet E ∪ wildPlaces K ⊆ S) :
    T.card ≤ Nat.card (selmerGroup (K := K) (S := (∅ : Set (FinitePrime K)))
        (n := axisPower b)) * (axisPower b)^S.card := by
  let G := selmerGroup (K := K) (S := (S : Set (FinitePrime K))) (n := axisPower b)
  let : Finite G := hfin _ _ S.finite_toSet (axisPower_pos b)
  let f (E : T) : G :=
    ⟨axisCode b ⟨E.val,haxis E.val E.property⟩,axisCode_mem b _ S (hs E.val E.property)⟩
  have hinj : Function.Injective f := by
    intro E F h
    apply Subtype.ext
    exact congrArg (fun x : {E : IsoClass K // OnAxis b E} => x.val)
      ((axisCode_injective b) (congrArg (fun g : G => g.val) h))
  exact (show T.card ≤ Nat.card G by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hinj).trans
      (powerSelmer_card_le S _ (axisPower_pos b))

end SelmerRank
