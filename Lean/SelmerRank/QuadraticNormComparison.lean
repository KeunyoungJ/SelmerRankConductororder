import SelmerRank.PrimitiveQuadraticEquiv
import SelmerRank.EllipticNormEquiv

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (W : WeierstrassCurve F)

abbrev extensionNormQuotient := W.toAffine.Point ⧸ (ellipticNorm (L:=E) W).range

omit [CharZero F] in
theorem extensionNormQuotient_two_kills (hdeg : Module.finrank F E ∣ 2)
    (x : extensionNormQuotient (E:=E) W) : 2 • x = 0 := by
  obtain ⟨k,hk⟩ := hdeg
  induction x using QuotientAddGroup.induction_on with
  | _ P =>
    change 2 • QuotientAddGroup.mk' _ P = 0
    rw [← map_nsmul]
    apply QuotientAddGroup.eq_zero_iff (2 • P) |>.mpr
    refine ⟨finiteExtensionPointMap (L:=E) W (k • P),?_⟩
    rw [ellipticNorm_of_base,smul_smul,← hk]

def normQuotientTwoDimension {G : Type} [AddCommGroup G] (S : AddSubgroup G)
    (hS : ∀ x : G ⧸ S, 2 • x=0) : ℕ :=
  letI : Module (ZMod 2) (G ⧸ S) := AddCommGroup.zmodModule hS
  Module.finrank (ZMod 2) (G ⧸ S)

theorem normQuotientTwoDimension_congr {G : Type} [AddCommGroup G] {S T : AddSubgroup G}
    (he : S=T) (hS : ∀ x : G ⧸ S, 2 • x=0) (hT : ∀ x : G ⧸ T, 2 • x=0) :
    normQuotientTwoDimension S hS = normQuotientTwoDimension T hT := by
  subst T
  rfl

def extensionNormDimension (hdeg : Module.finrank F E ∣ 2) : ℕ :=
  normQuotientTwoDimension (ellipticNorm (L:=E) W).range (extensionNormQuotient_two_kills W hdeg)

omit [CharZero F] in
theorem extensionNormDimension_degree_one (hdeg : Module.finrank F E ∣ 2)
    (h₁ : Module.finrank F E=1) : extensionNormDimension W hdeg = 0 := by
  have he : (ellipticNorm (L:=E) W).range = ⊤ := by
    apply top_unique
    intro P _
    exact ⟨finiteExtensionPointMap (L:=E) W P,by rw [ellipticNorm_of_base,h₁,one_smul]⟩
  let : Subsingleton (W.toAffine.Point ⧸ (⊤ : AddSubgroup W.toAffine.Point)) :=
    QuotientAddGroup.subsingleton_quotient_top
  have htop : ∀ x : W.toAffine.Point ⧸ (⊤ : AddSubgroup W.toAffine.Point), 2 • x=0 :=
    fun _ => Subsingleton.elim _ _
  unfold extensionNormDimension
  rw [normQuotientTwoDimension_congr he _ htop]
  let : Module (ZMod 2) (W.toAffine.Point ⧸ (⊤ : AddSubgroup W.toAffine.Point)) := AddCommGroup.zmodModule htop
  exact Module.finrank_zero_of_subsingleton

/-- Match the abstract quadratic norm quotient used by the local
Kramer formula with a primitive extension, including degree-one
completions at split primes. -/
theorem localNormIndex_eq_extensionNormDimension (d : Fˣ) (r : E)
    (hr : r^2=algebraMap F E (d:F)) (hgen : Algebra.adjoin F ({r}:Set E)=⊤)
    (hdeg : Module.finrank F E ∣ 2) :
    localNormIndex d W = extensionNormDimension W hdeg := by
  unfold localNormIndex
  split
  · rename_i h
    let e := primitiveQuadraticEquiv d r hr hgen h
    exact normQuotientTwoDimension_congr (ellipticNorm_range_equiv W e)
      (quadraticNormQuotient_two_kills d h W) (extensionNormQuotient_two_kills W hdeg)
  · rename_i h
    obtain ⟨t,ht⟩ := not_forall.mp h
    let e := primitiveQuadraticSplitEquiv d r hr hgen t (not_not.mp ht)
    have h₁ : Module.finrank F E=1 := e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self F)
    exact (extensionNormDimension_degree_one W hdeg h₁).symm

end SelmerRank
