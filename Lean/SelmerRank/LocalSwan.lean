import SelmerRank.ResidueArithmetic
import Mathlib.Data.Nat.Log

/-!
The Swan term at an arbitrary finite place of a number field. This is the
same division-field normalization as Conductor.Local, now over K_v.
Theorem IV.10.2 of Silverman's Advanced Topics (1994) supplies the
background assertions about this definition.
-/

set_option autoImplicit false
noncomputable section
open Filter WeierstrassCurve
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localTorsionCoordinates (W : WeierstrassCurve (LocalField v)) :
    Set (AlgebraicClosure (LocalField v)) :=
  {z | ∃ x y, ∃ h : (W.toAffine.baseChange (AlgebraicClosure (LocalField v))).Nonsingular x y,
    auxiliaryPrime v • Affine.Point.some x y h = 0 ∧ (z=x ∨ z=y)}

def localDivisionField (W : WeierstrassCurve (LocalField v)) :
    IntermediateField (LocalField v) (AlgebraicClosure (LocalField v)) :=
  IntermediateField.adjoin _ (localTorsionCoordinates v W)

section Ramification
variable (L : Type) [Field L] [Algebra (LocalField v) L]

def localExtensionIntegers : Subring L :=
  letI : Algebra (LocalIntegers v) L :=
    ((algebraMap (LocalField v) L).comp (algebraMap (LocalIntegers v) (LocalField v))).toAlgebra
  (integralClosure (LocalIntegers v) L).toSubring

def localLowerGroup (i : ℕ) : Set (L ≃ₐ[LocalField v] L) :=
  {σ | ∀ x : localExtensionIntegers v L, ∃ y : localExtensionIntegers v L,
    y ∈ (Ideal.jacobson (⊥ : Ideal (localExtensionIntegers v L)))^(i+1) ∧
      (y:L) = σ x-x}

end Ramification

def localFixedTorsion (W : WeierstrassCurve (LocalField v)) (i : ℕ) :
    Set (W.toAffine.baseChange (localDivisionField v W)).Point :=
  {P | auxiliaryPrime v • P = 0 ∧ ∀ σ ∈ localLowerGroup v (localDivisionField v W) i,
    Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = P}

def localSwanTerm (W : WeierstrassCurve (LocalField v)) (i : ℕ) : ℕ :=
  Nat.card (localLowerGroup v (localDivisionField v W) i) *
    (2-Nat.log (auxiliaryPrime v) (Nat.card (localFixedTorsion v W i)))

def IsLocalSwan (W : WeierstrassCurve (LocalField v)) (s : ℕ) : Prop :=
  let L := localDivisionField v W
  let g₀ := Nat.card (localLowerGroup v L 0)
  FiniteDimensional (LocalField v) L ∧ 0 < g₀ ∧
    (∀ i : ℕ, ∃ d : ℕ, d ≤ 2 ∧
      Nat.card (localFixedTorsion v W i) = auxiliaryPrime v ^ d) ∧
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range n, localSwanTerm v W (j+1) = g₀*s

theorem IsLocalSwan.unique {W : WeierstrassCurve (LocalField v)} {s t : ℕ}
    (hs : IsLocalSwan v W s) (ht : IsLocalSwan v W t) : s=t := by
  obtain ⟨_,h₀,_,hs⟩ := hs
  obtain ⟨_,_,_,ht⟩ := ht
  obtain ⟨_,a,b⟩ := (hs.and ht).exists
  exact Nat.eq_of_mul_eq_mul_left h₀ (a.symm.trans b)

/-- The local conductor exponent is the geometric tame term plus the Swan
conductor. The formula must hold on every minimal equation. -/
def HasLocalExponent (W : WeierstrassCurve (LocalField v)) (f : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ ∀ C : VariableChange (LocalField v), IsMinimal (LocalIntegers v) (C • W) →
    ((C • W).HasGoodReduction (LocalIntegers v) → f = 0) ∧
    ((C • W).HasMultiplicativeReduction (LocalIntegers v) → f = 1) ∧
    ((C • W).HasAdditiveReduction (LocalIntegers v) → ∃ s, IsLocalSwan v W s ∧ f = 2+s)

theorem HasLocalExponent.unique {W : WeierstrassCurve (LocalField v)} {f g : ℕ}
    (hf : HasLocalExponent v W f) (hg : HasLocalExponent v W g) : f = g := by
  obtain ⟨C,hC⟩ := W.exists_isMinimal (LocalIntegers v)
  have a := hf.2 C hC
  have b := hg.2 C hC
  let := hC
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (W := C • W) (LocalIntegers v) with h|h|h
  · exact (a.1 h).trans (b.1 h).symm
  · exact (a.2.1 h).trans (b.2.1 h).symm
  · obtain ⟨s,hs,rfl⟩ := a.2.2 h
    obtain ⟨t,ht,rfl⟩ := b.2.2 h
    rw [IsLocalSwan.unique v hs ht]

private theorem minimal_ge (W : WeierstrassCurve (LocalField v))
    (C D : VariableChange (LocalField v)) (hc : (C • W).IsMinimal (LocalIntegers v))
    (hd : (D • W).IsMinimal (LocalIntegers v)) :
    (IsDedekindDomain.HeightOneSpectrum.valuation (LocalField v)
      (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v))) (D • W).Δ ≤
    (IsDedekindDomain.HeightOneSpectrum.valuation (LocalField v)
      (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v))) (C • W).Δ := by
  let := hd
  let := hc
  have hi : ((D * C⁻¹) • (C • W)).IsIntegral (LocalIntegers v) := by
    rw [mul_smul,inv_smul_smul]
    infer_instance
  have h := hc.val_Δ_maximal.le hi
  rw [mul_smul,inv_smul_smul,one_smul] at h
  change (valuation_Δ_aux (LocalIntegers v) (D • W)).val ≤
    (valuation_Δ_aux (LocalIntegers v) (C • W)).val at h
  rwa [valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral] at h

theorem minimal_local_reduction_iff (W : WeierstrassCurve (LocalField v)) (hn : W.Δ ≠ 0)
    (C D : VariableChange (LocalField v))
    (hc : (C • W).IsMinimal (LocalIntegers v)) (hd : (D • W).IsMinimal (LocalIntegers v)) :
    ((C • W).HasGoodReduction (LocalIntegers v) ↔ (D • W).HasGoodReduction (LocalIntegers v)) ∧
    ((C • W).HasMultiplicativeReduction (LocalIntegers v) ↔
      (D • W).HasMultiplicativeReduction (LocalIntegers v)) ∧
    ((C • W).HasAdditiveReduction (LocalIntegers v) ↔
      (D • W).HasAdditiveReduction (LocalIntegers v)) := by
  let w := (IsDiscreteValuationRing.maximalIdeal (LocalIntegers v)).valuation (LocalField v)
  have he := le_antisymm (minimal_ge v W D C hd hc) (minimal_ge v W C D hc hd)
  have hu : w (↑C.u⁻¹ : LocalField v) = w (↑D.u⁻¹ : LocalField v) := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 12 ≠ 0)).mp
    apply mul_right_cancel₀ (w.ne_zero_iff.mpr hn)
    simpa only [variableChange_Δ,map_mul,map_pow,w] using he
  have h₄ : w (C • W).c₄ = w (D • W).c₄ := by
    rw [variableChange_c₄,variableChange_c₄,map_mul,map_mul,map_pow,map_pow,hu]
  unfold w at h₄
  simp only [hasGoodReduction_iff,hasMultiplicativeReduction_iff,hasAdditiveReduction_iff,
    hc,hd,he,h₄,iff_self,and_self]

theorem hasLocalExponent_of_swan (W : WeierstrassCurve (LocalField v)) (hn : W.Δ ≠ 0)
    (hs : ∃ s, IsLocalSwan v W s) : ∃ f, HasLocalExponent v W f := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨C,hc⟩ := W.exists_isMinimal (LocalIntegers v)
  refine ⟨if (C • W).HasGoodReduction (LocalIntegers v) then 0 else
    if (C • W).HasMultiplicativeReduction (LocalIntegers v) then 1 else 2+s,hn,?_⟩
  intro D hd
  obtain ⟨hg,hm,ha⟩ := minimal_local_reduction_iff v W hn C D hc hd
  refine ⟨fun h => ite_eq_left (hg.mpr h),fun h => ?_,fun h => ?_⟩
  · have a := hm.mpr h
    rw [ite_eq_right a.not_hasGoodReduction,ite_eq_left a]
  · have a := ha.mpr h
    exact ⟨s,hs,by rw [ite_eq_right a.not_hasGoodReduction,ite_eq_right a.not_hasMultiplicativeReduction]⟩

/-- Uniform conductor bound of Lockhart–Rosen–Silverman / Brumer–Kramer.
The valuations of 2 and 3 are normalized for this number field. -/
def localConductorBound : ℕ :=
  2 + 6*(coeffOrder v (2:K)).toNat + 3*(coeffOrder v (3:K)).toNat

/-- Normalized order of a nonzero local element. -/
def completionOrder (x : LocalField v) : ℤ := -(localValuation v x).log

/-- The explicit journal/book inputs from Silverman, Advanced Topics
IV.10.2, IV.10.4 (pp. 381–387) and IV.11.1 (p. 389). The Swan formula is
specified above. Ogg's formula is used only in its inequality consequence.
Uniqueness is a project proof. -/
structure LocalConductorInput (K : Type) [Field K] [NumberField K] : Prop where
  swanExists : ∀ v : FinitePrime K, ∀ W : WeierstrassCurve (LocalField v),
    W.Δ ≠ 0 → ∃ s, IsLocalSwan v W s
  tameSwanZero : ∀ v : FinitePrime K, 5 ≤ residueCharacteristic v →
    ∀ W : WeierstrassCurve (LocalField v), W.Δ ≠ 0 → IsLocalSwan v W 0
  conductorBound : ∀ v : FinitePrime K, ∀ W : WeierstrassCurve (LocalField v),
    ∀ f, HasLocalExponent v W f → f ≤ localConductorBound v
  oggBound : ∀ v : FinitePrime K, ∀ W : WeierstrassCurve (LocalField v),
    ∀ f, HasLocalExponent v W f → ∀ C : VariableChange (LocalField v),
      (C • W).IsMinimal (LocalIntegers v) → (f : ℤ) ≤ completionOrder v (C • W).Δ

def localConductorExponent (h : LocalConductorInput K) (W : WeierstrassCurve (LocalField v)) : ℕ :=
  if hn : W.Δ ≠ 0 then (hasLocalExponent_of_swan v W hn (h.swanExists v W hn)).choose else 0

theorem localConductorExponent_spec (h : LocalConductorInput K)
    (W : WeierstrassCurve (LocalField v)) (hn : W.Δ ≠ 0) :
    HasLocalExponent v W (localConductorExponent v h W) ∧
      localConductorExponent v h W ≤ localConductorBound v := by
  rw [localConductorExponent,dite_eq_left hn]
  have hf := (hasLocalExponent_of_swan v W hn (h.swanExists v W hn)).choose_spec
  exact ⟨hf,h.conductorBound v W _ hf⟩

end SelmerRank
