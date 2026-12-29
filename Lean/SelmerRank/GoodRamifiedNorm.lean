import SelmerRank.RamifiedQuadraticField

set_option autoImplicit false
noncomputable section
open WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped NumberField Classical

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

def residueShortCurve (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v) :
    WeierstrassCurve (LocalResidue v) :=
  ⟨0,0,0,IsLocalRing.residue _ p.1,IsLocalRing.residue _ p.2⟩

theorem residueShortCurve_zeroB (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hB : IsLocalRing.residue (LocalIntegers v) p.2 = 0) :
    residueShortCurve v p = shortZeroB (IsLocalRing.residue (LocalIntegers v) p.1) := by
  ext <;> simp [residueShortCurve,shortZeroB,hB]

theorem finitePoints_of_finite {F : Type} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Finite W.toAffine.Point := by
  let f : W.toAffine.Point → Option (F × F) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective f
  intro P Q h
  cases P <;> cases Q <;> simp [f] at h ⊢
  exact h

/-- Standard good reduction and formal-group facts over a totally
ramified quadratic extension of odd residue characteristic. The maps
are the two reduction homomorphisms to the common residue curve.
The norm is the actual sum of Galois conjugates constructed in
EllipticNorm; the kernel is divisible by 2. -/
def GoodRamifiedReductionInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : LocalIntegers v × LocalIntegers v),
    (6:𝓞 K) ∉ v.asIdeal → localValuation v (localEquation v p).Δ = 1 →
    ∃ (r : (localEquation v p).toAffine.Point →+ (residueShortCurve v p).toAffine.Point)
      (s : ((localEquation v p)⁄(OddQuadraticField v d hodd)).toAffine.Point →+
        (residueShortCurve v p).toAffine.Point),
      Function.Surjective r ∧ Function.Surjective s ∧
      (∀ P, r (ellipticNorm (localEquation v p) P) = 2 • s P) ∧
      ∀ P ∈ r.ker, ∃ Q ∈ r.ker, 2 • Q = P

def ellipticNormQuotient (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : LocalIntegers v × LocalIntegers v) :=
  (localEquation v p).toAffine.Point ⧸
    (ellipticNorm (L := OddQuadraticField v d hodd) (localEquation v p)).range

theorem goodRamifiedNorm_card (hR : GoodRamifiedReductionInput K)
    (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : LocalIntegers v × LocalIntegers v)
    (hv : (6:𝓞 K) ∉ v.asIdeal) (hgood : localValuation v (localEquation v p).Δ = 1) :
    Nat.card (ellipticNormQuotient v d hodd p) =
      Nat.card {P : (residueShortCurve v p).toAffine.Point // P+P = 0} := by
  obtain ⟨r,s,hr,hs,hN,hdiv⟩ := hR v d hodd p hv hgood
  let W := localEquation v p
  let N := ellipticNorm (L := OddQuadraticField v d hodd) W
  let i := finiteExtensionPointMap (L := OddQuadraticField v d hodd) W
  have hi (P : W.toAffine.Point) : N (i P) = 2 • P := by
    rw [show N (i P) = ellipticNorm W (finiteExtensionPointMap W P) from rfl,ellipticNorm_of_base,oddQuadraticField_finrank]
  let := finitePoints_of_finite (residueShortCurve v p)
  exact (Nat.card_congr (normReductionEquiv N r hr (normReduction_image_eq N r s hs hN)
    (normReduction_kernel_le N i r hi hdiv)).toEquiv).trans divisionQuotient_two_card

theorem localResidueUnit_good (v : FinitePrime K) (p : LocalIntegers v × LocalIntegers v)
    (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hA : IsLocalRing.residue (LocalIntegers v) p.1 ≠ 0)
    (hB : IsLocalRing.residue (LocalIntegers v) p.2 = 0) :
    localValuation v (localEquation v p).Δ = 1 := by
  have h2 := tameResidue_two_ne_zero v hv
  have hh : IsLocalRing.residue (LocalIntegers v) (localDiscriminant v p) ≠ 0 := by
    rw [localDiscriminant,localForm,map_mul,map_neg,map_ofNat,map_add,map_mul,map_mul,map_pow,map_pow,hB]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (show (16:LocalResidue v) ≠ 0 from by rw [show (16:LocalResidue v)=2^4 by norm_num]; exact pow_ne_zero _ h2))
      (mul_ne_zero (show (4:LocalResidue v) ≠ 0 from by rw [show (4:LocalResidue v)=2^2 by norm_num]; exact pow_ne_zero _ h2)
        (pow_ne_zero _ hA))
  rw [localEquation_disc]
  apply (adicCompletionIntegers.isUnit_iff_valued_eq_one).mp
  exact (IsLocalRing.notMem_maximalIdeal.mp (fun he => hh ((IsLocalRing.residue_eq_zero_iff _).mpr he)))

theorem goodRamifiedNorm_zeroB_card (hR : GoodRamifiedReductionInput K)
    (v : FinitePrime K) (d : Kˣ) (hodd : ¬ (2:ℤ) ∣ ordPrime K v d)
    (p : LocalIntegers v × LocalIntegers v) (hv : (6:𝓞 K) ∉ v.asIdeal)
    (hA : IsLocalRing.residue (LocalIntegers v) p.1 ≠ 0)
    (hB : IsLocalRing.residue (LocalIntegers v) p.2 = 0) :
    Nat.card (ellipticNormQuotient v d hodd p) =
      if ∃ y : LocalResidue v, y^2 = -(IsLocalRing.residue (LocalIntegers v) p.1) then 4 else 2 := by
  rw [goodRamifiedNorm_card hR v d hodd p hv (localResidueUnit_good v p hv hA hB)]
  rw [residueShortCurve_zeroB v p hB]
  exact shortZeroB_twoTorsion_card _ (tameResidue_two_ne_zero v hv) hA

end SelmerRank
