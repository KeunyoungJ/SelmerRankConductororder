import SelmerRank.Kummer
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

section Extension

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)

abbrev ExtensionGeometricPoints := (W⁄(AlgebraicClosure L)).toAffine.Point

def extensionPointMap (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    GeometricPoints W →+ ExtensionGeometricPoints (L := L) W :=
  Affine.Point.map (W' := W) i

def extensionRationalMap :
    (W⁄L).toAffine.Point →+ ExtensionGeometricPoints (L := L) W :=
  Affine.Point.baseChange (W' := W) L (AlgebraicClosure L)

def extensionGaloisMap (σ : GaloisAut L) :
    ExtensionGeometricPoints (L := L) W →+ ExtensionGeometricPoints (L := L) W :=
  Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K)

def restriction (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    GaloisAut L →* GaloisAut K :=
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := i.toAlgebra
  (Field.absoluteGaloisGroup.mapOfAlgebra K L).toMonoidHom

theorem restriction_commutes (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (σ : GaloisAut L) (x : AlgebraicClosure K) :
    i (restriction i σ x) = σ (i x) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := i.toAlgebra
  exact (σ.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

theorem extensionPointMap_equivariant (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (σ : GaloisAut L) (P : GeometricPoints W) :
    extensionPointMap W i (galoisPointMap W (restriction i σ) P) =
      extensionGaloisMap W σ (extensionPointMap W i P) := by
  unfold extensionPointMap galoisPointMap extensionGaloisMap
  rw [Affine.Point.map_map, Affine.Point.map_map]
  have he : i.comp (restriction i σ).toAlgHom = (σ.toAlgHom.restrictScalars K).comp i :=
    AlgHom.ext (restriction_commutes i σ)
  rw [he]

theorem extensionPointMap_rational (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (P : W.toAffine.Point) :
    extensionPointMap W i (rationalPointMap W P) =
      extensionRationalMap (L := L) W (Affine.Point.baseChange (W' := W) K L P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    simp only [Affine.Point.some.injEq]
    constructor <;> change i (algebraMap K (AlgebraicClosure K) _) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L _)
    all_goals rw [i.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]

/-- A representative is in the local Kummer image precisely when its
restriction is the coboundary of a geometric division point of a local
rational point. Allowing a change by a torsion coboundary is automatic,
since it changes the division point by a torsion point. -/
def LocalKummerCondition (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {m : ℕ} (c : TorsionCocycle W m) : Prop :=
  ∃ Q : ExtensionGeometricPoints (L := L) W, (∃ P : (W⁄L).toAffine.Point,
    m • Q = extensionRationalMap W P) ∧
    ∀ σ : GaloisAut L, extensionPointMap W i (c.val (restriction i σ)) =
      extensionGaloisMap W σ Q - Q

theorem localKummerCondition_of_equiv (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {m : ℕ} {c c' : TorsionCocycle W m}
    (he : (torsionCocycleSetoid W m).r c c')
    (hc : LocalKummerCondition W i c') : LocalKummerCondition W i c := by
  obtain ⟨R,hR,he'⟩ := he
  obtain ⟨Q, ⟨P,hP⟩,hQ⟩ := hc
  refine ⟨Q + extensionPointMap W i R,⟨P,?_⟩,?_⟩
  · rw [nsmul_add,← map_nsmul,hR,map_zero,add_zero,hP]
  · intro σ
    rw [he',map_add,hQ,coboundary,map_sub,extensionPointMap_equivariant,map_add]
    abel

theorem localKummerCondition_kummer (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {m : ℕ} (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hQ : m • Q = rationalPointMap W P) :
    LocalKummerCondition W i (kummerCocycle W P Q hQ) := by
  refine ⟨extensionPointMap W i Q,⟨Affine.Point.baseChange (W' := W) K L P,?_⟩,?_⟩
  · rw [← map_nsmul,hQ,extensionPointMap_rational]
  · intro σ
    change extensionPointMap W i (coboundary W Q (restriction i σ)) = _
    rw [coboundary,map_sub,extensionPointMap_equivariant]

/-- Local Kummer membership on continuous Galois cohomology. -/
def localKummerImage (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    {m : ℕ} (c : TorsionH1 W m) : Prop :=
  Quotient.lift (LocalKummerCondition W i)
    (fun _ _ he => propext ⟨localKummerCondition_of_equiv W i
      ((torsionCocycleSetoid W m).iseqv.symm he), localKummerCondition_of_equiv W i he⟩) c

end Extension

section NumberField

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

/-- At each finite and infinite place we use a chosen embedding of the
algebraic closure into the algebraic closure of the completion. -/
def finitePlaceEmbedding (v : FinitePrime K) :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) :=
  IsAlgClosed.lift

def infinitePlaceEmbedding (v : NumberField.InfinitePlace K) :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion :=
  IsAlgClosed.lift

/-- The finite-level Selmer set consists of continuous H¹(K,E[m]) classes
in the Kummer image at every finite and infinite place. -/
def SelmerClasses (m : ℕ) :=
  {c : TorsionH1 W m //
    (∀ v : FinitePrime K, localKummerImage W (finitePlaceEmbedding v) c) ∧
    (∀ v : NumberField.InfinitePlace K, localKummerImage W (infinitePlaceEmbedding v) c)}

theorem kummerClass_local_conditions {m : ℕ} (h : DivisionPointInput W m)
    (P : W.toAffine.Point) :
    (∀ v : FinitePrime K, localKummerImage W (finitePlaceEmbedding v) (kummerClass W h P)) ∧
    (∀ v : NumberField.InfinitePlace K,
      localKummerImage W (infinitePlaceEmbedding v) (kummerClass W h P)) := by
  constructor <;> intro v
  · exact localKummerCondition_kummer W (finitePlaceEmbedding v) P _ _
  · exact localKummerCondition_kummer W (infinitePlaceEmbedding v) P _ _

def kummerToSelmer {m : ℕ} (h : DivisionPointInput W m) :
    DivisionQuotient W.toAffine.Point m → SelmerClasses W m :=
  fun x => ⟨kummerQuotient W h x, by
    induction x using QuotientAddGroup.induction_on with
    | _ P => exact kummerClass_local_conditions W h P⟩

theorem kummerToSelmer_injective {m : ℕ} (h : DivisionPointInput W m) :
    Function.Injective (kummerToSelmer W h) :=
  fun _ _ he => kummerQuotient_injective W h (congrArg Subtype.val he)

/-- The rank lower bound now uses the explicit local Kummer conditions.
Finiteness of Selmer and geometric division points remain separate inputs. -/
theorem pow_rank_le_selmer (hMW : MordellWeilInput K) (E : IsoClass K)
    {m : ℕ} (hm : 0 < m) (hDiv : DivisionPointInput (shortCurve E.out) m)
    [Finite (SelmerClasses (shortCurve E.out) m)] :
    m ^ classRank K E ≤ Nat.card (SelmerClasses (shortCurve E.out) m) :=
  rank_bound_of_kummer K hMW E hm _ (kummerToSelmer _ hDiv) (kummerToSelmer_injective _ hDiv)

theorem selmerClasses_one_unique : Nonempty (Unique (SelmerClasses W 1)) := by
  let h : DivisionPointInput W 1 := fun P => ⟨rationalPointMap W P, by simp⟩
  let z := kummerToSelmer W h 0
  refine ⟨⟨⟨z⟩,?_⟩⟩
  intro c
  apply Subtype.ext
  generalize c.val = q₁
  generalize z.val = q₂
  induction q₁ using Quotient.inductionOn with
  | _ a =>
    induction q₂ using Quotient.inductionOn with
    | _ b =>
      apply Quotient.sound
      refine ⟨0,by simp,fun σ => ?_⟩
      have ha := a.torsion σ
      have hb := b.torsion σ
      simp at ha hb
      simp [ha,hb,coboundary]

/-- A family with actual rational point rank and finite-level Selmer classes.
The parameters supply the conductor norm and sign. The Selmer classes
are computed on the chosen short representative. Coordinate change
induces `selmerChangeEquiv` and preserves their cardinality by
`selmer_card_of_equiv`. -/
def selmerPointFamily (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool) : Family K where
  norm := norm
  negative := negative
  rank := classRank K
  selmer := fun m E => SelmerClasses (shortCurve E.out) m

theorem selmerPointFamily_one (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (E : IsoClass K) : selmerSize (selmerPointFamily norm negative) 1 E = 1 := by
  obtain ⟨u⟩ := selmerClasses_one_unique (shortCurve E.out)
  let := u
  change (Nat.card (SelmerClasses (shortCurve E.out) 1) : ℝ) = 1
  simp

theorem selmerPointFamily_rank_bound (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (hMW : MordellWeilInput K)
    (hDiv : ∀ E : IsoClass K, DivisionPointInput (shortCurve E.out) 5)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 5)) :
    ∀ E, (5 : ℝ)^((selmerPointFamily norm negative).rank E) ≤
      selmerSize (selmerPointFamily norm negative) 5 E := by
  intro E
  let := hfin E
  have hh := pow_rank_le_selmer (K := K) hMW E (m := 5) (by decide) (hDiv E)
  change (5 : ℝ)^classRank K E ≤ (Nat.card (SelmerClasses (shortCurve E.out) 5) : ℝ)
  exact_mod_cast hh

end NumberField

end SelmerRank
