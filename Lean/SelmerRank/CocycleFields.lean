import SelmerRank.Selmer
import Mathlib.Data.Finite.Perm
import Mathlib.Topology.Algebra.OpenSubgroup

set_option autoImplicit false
noncomputable section
open WeierstrassCurve Filter
open scoped Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] {W : WeierstrassCurve K} {m : ℕ}

abbrev GeometricTorsion (W : WeierstrassCurve K) (m : ℕ) :=
  {P : GeometricPoints W // m • P = 0}

def torsionZero (W : WeierstrassCurve K) (m : ℕ) : GeometricTorsion W m :=
  ⟨0,by simp⟩

/-- A cocycle gives an affine action on the torsion point set.
Using permutations gives a uniform factorial bound on the size of the target
group once the cardinality of E[m] is known. -/
def cocycleAction (c : TorsionCocycle W m) (σ : GaloisAut K)
    (P : GeometricTorsion W m) : GeometricTorsion W m :=
  ⟨c.val σ + galoisPointMap W σ P.val, by
    rw [nsmul_add,c.torsion,← map_nsmul,P.property,map_zero,zero_add]⟩

theorem cocycle_val_one (c : TorsionCocycle W m) : c.val 1 = 0 := by
  have hh := c.cocycle 1 1
  rw [one_mul,galoisPointMap_one] at hh
  exact (add_left_cancel (show c.val 1 + c.val 1 = c.val 1 + 0 by simpa using hh.symm))

theorem cocycleAction_one (c : TorsionCocycle W m) (P : GeometricTorsion W m) :
    cocycleAction c 1 P = P := by
  apply Subtype.ext
  simp [cocycleAction,cocycle_val_one,galoisPointMap_one]

theorem cocycleAction_mul (c : TorsionCocycle W m) (σ τ : GaloisAut K)
    (P : GeometricTorsion W m) :
    cocycleAction c (σ*τ) P = cocycleAction c σ (cocycleAction c τ P) := by
  apply Subtype.ext
  simp only [cocycleAction,c.cocycle,galoisPointMap_mul,map_add,add_assoc]

def cocyclePerm (c : TorsionCocycle W m) : GaloisAut K →* Equiv.Perm (GeometricTorsion W m) where
  toFun σ :=
    { toFun := cocycleAction c σ
      invFun := cocycleAction c σ⁻¹
      left_inv := fun P => by rw [← cocycleAction_mul,inv_mul_cancel,cocycleAction_one]
      right_inv := fun P => by rw [← cocycleAction_mul,mul_inv_cancel,cocycleAction_one] }
  map_one' := Equiv.ext (cocycleAction_one c)
  map_mul' σ τ := Equiv.ext (cocycleAction_mul c σ τ)

theorem cocyclePerm_val (c : TorsionCocycle W m) (σ : GaloisAut K) :
    ((cocyclePerm c σ) (torsionZero W m)).val = c.val σ := by
  change c.val σ + galoisPointMap W σ 0 = c.val σ
  simp

theorem cocyclePerm_injective (a b : TorsionCocycle W m)
    (he : cocyclePerm a = cocyclePerm b) : a = b := by
  have hv : a.val = b.val := funext fun σ => by
    rw [← cocyclePerm_val a σ, ← cocyclePerm_val b σ, he]
  cases a
  cases b
  cases hv
  rfl

theorem mem_cocyclePerm_ker_iff (c : TorsionCocycle W m) (σ : GaloisAut K) :
    σ ∈ (cocyclePerm c).ker ↔ c.val σ = 0 ∧
      ∀ P : GeometricTorsion W m, galoisPointMap W σ P.val = P.val := by
  change cocyclePerm c σ = 1 ↔ _
  constructor
  · intro h
    have hzero : c.val σ = 0 := by
      rw [← cocyclePerm_val c σ,h]
      rfl
    refine ⟨hzero,fun P => ?_⟩
    have hp := congrArg Subtype.val (Equiv.congr_fun h P)
    change c.val σ + galoisPointMap W σ P.val = P.val at hp
    simpa [hzero] using hp
  · rintro ⟨hzero,hfix⟩
    apply Equiv.ext
    intro P
    apply Subtype.ext
    change c.val σ + galoisPointMap W σ P.val = P.val
    simp [hzero,hfix P]

theorem cocycleAction_locallyConstant (c : TorsionCocycle W m) (P : GeometricTorsion W m) :
    IsLocallyConstant (fun σ : GaloisAut K => cocycleAction c σ P) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  filter_upwards [c.locallyConstant.eventually_eq σ,
    (galoisPointMap_locallyConstant W P.val).eventually_eq σ] with τ h1 h2
  exact Subtype.ext (by simp only [cocycleAction,h1,h2])

theorem cocyclePerm_locallyConstant [Finite (GeometricTorsion W m)]
    (c : TorsionCocycle W m) : IsLocallyConstant (cocyclePerm c) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have he : ∀ᶠ τ in 𝓝 σ, ∀ P : GeometricTorsion W m,
      cocycleAction c τ P = cocycleAction c σ P :=
    Filter.eventually_all.mpr fun P => (cocycleAction_locallyConstant c P).eventually_eq σ
  exact he.mono fun τ h => Equiv.ext h

theorem cocyclePerm_ker_open [Finite (GeometricTorsion W m)] (c : TorsionCocycle W m) :
    IsOpen ((cocyclePerm c).ker : Set (GaloisAut K)) :=
  (cocyclePerm_locallyConstant c).isOpen_fiber 1

def cocycleClosedKernel [Finite (GeometricTorsion W m)] (c : TorsionCocycle W m) :
    ClosedSubgroup (GaloisAut K) :=
  ⟨(cocyclePerm c).ker, (cocyclePerm c).ker.isClosed_of_isOpen (cocyclePerm_ker_open c)⟩

/-- The fixed field of the kernel of the continuous affine action. -/
def cocycleField (c : TorsionCocycle W m) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (cocyclePerm c).ker

theorem cocycleField_fixingSubgroup [CharZero K] [Finite (GeometricTorsion W m)]
    (c : TorsionCocycle W m) :
    (cocycleField c).fixingSubgroup = (cocyclePerm c).ker :=
  InfiniteGalois.fixingSubgroup_fixedField (cocycleClosedKernel c)

theorem cocycleField_finite_galois [CharZero K] [Finite (GeometricTorsion W m)]
    (c : TorsionCocycle W m) :
    FiniteDimensional K (cocycleField c) ∧ IsGalois K (cocycleField c) := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
  rw [cocycleField_fixingSubgroup]
  exact ⟨cocyclePerm_ker_open c,inferInstance⟩

theorem cocycleField_degree_le [CharZero K] [Finite (GeometricTorsion W m)]
    (c : TorsionCocycle W m) :
    Module.finrank K (cocycleField c) ≤ (Nat.card (GeometricTorsion W m)).factorial := by
  obtain ⟨hf,hg⟩ := cocycleField_finite_galois c
  let H := cocycleClosedKernel c
  let : H.Normal := by change (cocyclePerm c).ker.Normal; infer_instance
  have he := InfiniteGalois.normalAutEquivQuotient H
  rw [← IsGalois.card_aut_eq_finrank]
  have hcard : Nat.card (GaloisAut K ⧸ (cocyclePerm c).ker) =
      Nat.card (↥(cocycleField c) ≃ₐ[K] ↥(cocycleField c)) := by
    exact Nat.card_congr he.toEquiv
  rw [← hcard]
  change Nat.card (GaloisAut K ⧸ (cocyclePerm c).ker) ≤ _
  rw [← Subgroup.index_eq_card, Subgroup.index_ker, ← Nat.card_perm]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- All cocycles whose affine action cuts out the same embedded field. -/
abbrev CocycleFieldFiber (W : WeierstrassCurve K) (m : ℕ)
    (L : IntermediateField K (AlgebraicClosure K)) :=
  {c : TorsionCocycle W m // cocycleField c = L}

/-- Uniform bound on the number of cocycles with a prescribed fixed field.
The field determines the kernel, so each action factors through a finite
quotient of order at most the order of the target permutation group. -/
theorem cocycleField_fiber_bound [CharZero K] [Finite (GeometricTorsion W m)]
    (L : IntermediateField K (AlgebraicClosure K)) :
    Finite (CocycleFieldFiber W m L) ∧
      Nat.card (CocycleFieldFiber W m L) ≤
        let B := (Nat.card (GeometricTorsion W m)).factorial
        B ^ B := by
  by_cases hne : Nonempty (CocycleFieldFiber W m L)
  · let c₀ := hne.some
    let H := (cocyclePerm c₀.val).ker
    let Q := GaloisAut K ⧸ H
    let P := Equiv.Perm (GeometricTorsion W m)
    let B := Nat.card P
    have hB : B = (Nat.card (GeometricTorsion W m)).factorial := Nat.card_perm
    have hker (c : CocycleFieldFiber W m L) : H = (cocyclePerm c.val).ker := by
      rw [← cocycleField_fixingSubgroup c.val, c.property, ← c₀.property,
        cocycleField_fixingSubgroup]
    let encode : CocycleFieldFiber W m L → Q → P := fun c =>
      QuotientGroup.lift H (cocyclePerm c.val) (hker c).le
    have hi : Function.Injective encode := by
      intro c d he
      apply Subtype.ext
      apply cocyclePerm_injective
      ext σ : 1
      exact congrFun he (QuotientGroup.mk' H σ)
    let e := QuotientGroup.quotientKerEquivRange (cocyclePerm c₀.val)
    let : Finite Q := Finite.of_equiv _ e.symm.toEquiv
    have hQ : Nat.card Q ≤ B :=
      (Nat.card_congr e.toEquiv).le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    refine ⟨Finite.of_injective encode hi,?_⟩
    have hcard := Nat.card_le_card_of_injective encode hi
    rw [Nat.card_fun] at hcard
    change Nat.card (CocycleFieldFiber W m L) ≤ _
    rw [← hB]
    exact hcard.trans (Nat.pow_le_pow_right (by
      change 0 < Nat.card P
      exact Nat.card_pos) hQ)
  · let : IsEmpty (CocycleFieldFiber W m L) := not_nonempty_iff.mp hne
    exact ⟨inferInstance,by simp⟩

section AbsoluteFields

variable [NumberField K]

/-- Fix a single embedding of the algebraic closure of K into Qbar.
This allows the fields cut out by all cocycles to be counted as embedded
absolute number fields. -/
def absoluteEmbedding (K : Type) [Field K] [NumberField K] :
    AlgebraicClosure K →ₐ[ℚ] AlgebraicClosure ℚ := by
  letI := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  exact IsAlgClosed.lift

def absoluteCocycleField [Finite (GeometricTorsion W m)]
    (c : TorsionCocycle W m) : AbsoluteSubfield := by
  letI : FiniteDimensional K (cocycleField c) := (cocycleField_finite_galois c).1
  letI : FiniteDimensional ℚ (cocycleField c) := FiniteDimensional.trans ℚ K _
  let L := (cocycleField c).restrictScalars ℚ
  letI : FiniteDimensional ℚ L := ‹FiniteDimensional ℚ (cocycleField c)›
  exact ⟨L.map (absoluteEmbedding K), LinearEquiv.finiteDimensional
    (L.equivMap (absoluteEmbedding K)).toLinearEquiv⟩

theorem absoluteCocycleField_degree [Finite (GeometricTorsion W m)]
    (c : TorsionCocycle W m) :
    fieldDegree (absoluteCocycleField c) = Module.finrank ℚ K * Module.finrank K (cocycleField c) := by
  let : FiniteDimensional K (cocycleField c) := (cocycleField_finite_galois c).1
  let : FiniteDimensional ℚ (cocycleField c) := FiniteDimensional.trans ℚ K _
  change Module.finrank ℚ ((cocycleField c).restrictScalars ℚ |>.map (absoluteEmbedding K)) = _
  exact (((cocycleField c).restrictScalars ℚ).equivMap (absoluteEmbedding K)).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_mul_finrank ℚ K (cocycleField c)).symm

theorem cocycleField_eq_of_absolute_eq [Finite (GeometricTorsion W m)]
    {c d : TorsionCocycle W m} (he : absoluteCocycleField c = absoluteCocycleField d) :
    cocycleField c = cocycleField d := by
  apply IntermediateField.restrictScalars_injective ℚ
  apply IntermediateField.map_injective (absoluteEmbedding K)
  exact congrArg Subtype.val he

/-- A finite code for the actual cocycles in a fixed-field fiber. -/
def cocycleFiberCode [Finite (GeometricTorsion W m)]
    (L : IntermediateField K (AlgebraicClosure K)) :
    CocycleFieldFiber W m L ↪ Fin
      (((Nat.card (GeometricTorsion W m)).factorial)^((Nat.card (GeometricTorsion W m)).factorial)) := by
  obtain ⟨hf,hc⟩ := cocycleField_fiber_bound (W := W) (m := m) L
  letI := hf
  exact (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

/-- The injective degree/support code for local Kummer classes.
The remaining arithmetic inputs are the uniform torsion bound and the
ramification statement for the fields cut out by Selmer cocycles. -/
theorem selmer_code_of_ramification [Finite (GeometricTorsion W m)]
    (N B : ℕ) (hB : Nat.card (GeometricTorsion W m) ≤ B)
    (hRam : ∀ c : SelmerClasses W m, supportedDiscriminant N (absoluteCocycleField c.val.out)) :
    ∃ encode : SelmerClasses W m →
        boundedSupport (Module.finrank ℚ K * B.factorial) N × Fin (B.factorial ^ B.factorial),
      Function.Injective encode := by
  let f : SelmerClasses W m → TorsionCocycle W m := fun c => c.val.out
  have hf : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    exact (Quotient.out_eq c.val).symm.trans
      ((congrArg (Quotient.mk (torsionCocycleSetoid W m)) he).trans (Quotient.out_eq d.val))
  have hcard : ((Nat.card (GeometricTorsion W m)).factorial)^((Nat.card (GeometricTorsion W m)).factorial)
      ≤ B.factorial ^ B.factorial := by
    have hle := Nat.factorial_le hB
    exact (Nat.pow_le_pow_left hle _).trans (Nat.pow_le_pow_right (Nat.factorial_pos _) hle)
  let field : SelmerClasses W m → boundedSupport (Module.finrank ℚ K * B.factorial) N :=
    fun c => ⟨absoluteCocycleField (f c), by
      refine ⟨?_,hRam c⟩
      rw [absoluteCocycleField_degree]
      exact Nat.mul_le_mul_left _ ((cocycleField_degree_le (f c)).trans (Nat.factorial_le hB))⟩
  let code (c : SelmerClasses W m) :=
    Fin.castLE hcard (cocycleFiberCode (cocycleField (f c)) ⟨f c,rfl⟩)
  refine ⟨fun c => (field c,code c),?_⟩
  intro c d he
  have hF : cocycleField (f c) = cocycleField (f d) :=
    cocycleField_eq_of_absolute_eq (congrArg Subtype.val (congrArg Prod.fst he))
  have hC := Fin.castLE_injective hcard (congrArg Prod.snd he)
  apply hf
  -- The codes are chosen fiberwise, so equality of fields lets us compare
  -- the two codes in the same fiber.
  have hsub : (⟨f c,rfl⟩ : CocycleFieldFiber W m (cocycleField (f c))) =
      ⟨f d,hF.symm⟩ := by
    apply (cocycleFiberCode (cocycleField (f c))).injective
    exact hC.trans (by
      generalize cocycleField (f c) = L at hF ⊢
      cases hF
      rfl)
  exact congrArg Subtype.val hsub

/-- The two geometric multiplication facts for elliptic curves in
characteristic zero (Silverman, AEC, III §§4,6). The exact proof source
or published statement is recorded as a separate external input. -/
def GeometricMultiplicationInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (E : IsoClass K) (m : ℕ), 0 < m →
    (∀ Q : GeometricPoints (shortCurve E.out), ∃ P, m • P = Q) ∧
    Finite (GeometricTorsion (shortCurve E.out) m) ∧
    Nat.card (GeometricTorsion (shortCurve E.out) m) ≤ m^2

theorem divisionPoint_of_geometric_multiplication (h : GeometricMultiplicationInput K)
    (E : IsoClass K) {m : ℕ} (hm : 0 < m) : DivisionPointInput (shortCurve E.out) m :=
  fun P => (h E m hm).1 (rationalPointMap _ P)

/-- The field count for the explicit Selmer classes. The remaining local
arithmetic input says the cocycle fields ramify only at primes dividing
m times the absolute discriminant of K times the conductor norm.
The finite encoding itself has now been proved. -/
theorem individual_selmer_bound_of_ramification
    (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hG : GeometricMultiplicationInput K) (m : ℕ) (hm : 0 < m)
    (hN : ∀ E, 0 < norm E)
    (hRam : ∀ (E : IsoClass K) (c : SelmerClasses (shortCurve E.out) m),
      letI := (hG E m hm).2.1
      supportedDiscriminant ((m * (NumberField.discr K).natAbs) * norm E)
        (absoluteCocycleField c.val.out)) :
    (∀ E, Finite ((selmerPointFamily norm negative).selmer m E)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ E,
          selmerSize (selmerPointFamily norm negative) m E ≤ C₀ * (norm E : ℝ)^ε := by
  let A := m * (NumberField.discr K).natAbs
  let B := (m^2).factorial
  have hA : 0 < A := Nat.mul_pos hm (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hcode (E : IsoClass K) : ∃ encode : SelmerClasses (shortCurve E.out) m →
      boundedSupport (Module.finrank ℚ K * B) (A * norm E) × Fin (B^B),
      Function.Injective encode := by
    let := (hG E m hm).2.1
    exact selmer_code_of_ramification _ (m^2) (hG E m hm).2.2 (hRam E)
  choose enc henc using hcode
  exact individual_selmer_of_encoding (selmerPointFamily norm negative) C hf m
    (Module.finrank ℚ K * B) A (B^B) hA hN enc henc

/-- The finite range m = 1,…,5 uses a common constant in the individual
Selmer bound. The m = 1 term is included in the actual family. -/
theorem uniform_selmer_bounds_of_ramification
    (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (hG : GeometricMultiplicationInput K)
    (hN : ∀ E, 0 < norm E)
    (hRam : ∀ (m : ℕ) (hm : 0 < m) (_ : m ≤ 5)
      (E : IsoClass K) (c : SelmerClasses (shortCurve E.out) m),
      letI := (hG E m hm).2.1
      supportedDiscriminant ((m * (NumberField.discr K).natAbs) * norm E)
        (absoluteCocycleField c.val.out)) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E, Finite ((selmerPointFamily norm negative).selmer m E)) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 5 → ∀ E,
          selmerSize (selmerPointFamily norm negative) m E ≤ C₀ * (norm E : ℝ)^ε := by
  have hh (m : ℕ) (hm : 1 ≤ m) (hm5 : m ≤ 5) :=
    individual_selmer_bound_of_ramification norm negative C hf hG m hm hN (hRam m hm hm5)
  refine ⟨fun m hm hm5 => (hh m hm hm5).1,?_⟩
  intro ε hε
  have hC (m : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (1 ≤ m → m ≤ 5 → ∀ E,
      selmerSize (selmerPointFamily norm negative) m E ≤ C₀ * (norm E : ℝ)^ε) := by
    by_cases hm : 1 ≤ m ∧ m ≤ 5
    · obtain ⟨c,hc,hbound⟩ := (hh m hm.1 hm.2).2 ε hε
      exact ⟨c,hc,fun _ _ => hbound⟩
    · exact ⟨0,le_rfl,fun h1 h2 => (hm ⟨h1,h2⟩).elim⟩
  choose b hb hbound using hC
  refine ⟨∑ m ∈ Finset.range 6, b m, Finset.sum_nonneg (fun _ _ => hb _),?_⟩
  intro m hm hm5 E
  apply (hbound m hm hm5 E).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Finset.single_le_sum (fun i _ => hb i) (Finset.mem_range.mpr (by omega))

end AbsoluteFields

end SelmerRank
