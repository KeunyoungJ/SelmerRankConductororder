import SelmerRank.HigherTransportRetained
import SelmerRank.RepresentationCentralDescent
import SelmerRank.QuadricAdelicAction
import SelmerRank.PfaffianAdelicAction

/-! The geometric part of a translation datum is the identification
of the section stabilizer with torsion. The base map, the group action,
and Galois descent are supplied by the central quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open WeierstrassCurve MulAction
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherSiegel
attribute [local instance] QuadricAdelicAction.action PfaffianAdelicAction.action

variable {F : Type} [Field F] [CharZero F] {W : WeierstrassCurve F} {m : ℕ}
local notation "L" => AlgebraicClosure F

structure SectionTranslations (W : WeierstrassCurve F) (m : ℕ) {G V : Type}
    [Group G] [MulAction G V] (v : V) (γ : GaloisAut F → G →* G) where
  ρ : GeometricTorsion W m ≃ stabilizer G v
  add : ∀ P Q, (ρ (torsionAdd P Q)).val = (ρ P).val * (ρ Q).val
  galois : ∀ σ P, γ σ (ρ P).val = (ρ ⟨galoisPointMap W σ P.val,
    by rw [←map_nsmul,P.property,map_zero]⟩).val

variable (a b k : ℕ) (r s : ℤ) (hdet : (a:ℤ)*k*r+(b:ℤ)*s=0)
    (ha : 0<a) (hb : 0<b) (h : r=1 ∨ s=1) {d : ℕ}
local notation "Q" E => matrixCentralQuotient (F:=E) a b k r s hdet
local notation "baseMap" => matrixCentralQuotientMap a b k r s hdet (algebraMap F L)

def centralTranslation [MulAction (Q F) (Fin d → F)] [MulAction (Q L) (Fin d → L)]
    (v : Fin d → L)
    (hbase : ∀ g : Q F, ∀ x : Fin d → F, algebraMap F L ∘ (g • x) = baseMap g • (algebraMap F L ∘ x))
    (T : SectionTranslations W m v (fun σ => matrixCentralQuotientMap a b k r s hdet σ.toRingHom)) :
    TranslationData W m (Q F) (Q L) (Fin d → F) (Fin d → L) where
  j := baseMap
  inj := matrixCentralQuotient_base_injective a b k r s hdet ha hb h
  base x := algebraMap F L ∘ x
  equivariant := hbase
  γ σ := matrixCentralQuotientMap a b k r s hdet σ.toRingHom
  fixed σ g := (matrixCentralQuotient_fixed_iff_range a b k r s hdet ha hb h _).mpr ⟨g,rfl⟩ σ
  v := v
  ρ := T.ρ
  add := T.add
  galois := T.galois

include ha hb h in
theorem central_fixed (g : Q L)
    (hg : ∀ σ : GaloisAut F, matrixCentralQuotientMap a b k r s hdet σ.toRingHom g = g) :
    g ∈ Set.range baseMap :=
  (matrixCentralQuotient_fixed_iff_range a b k r s hdet ha hb h g).mp hg

omit [CharZero F] in
theorem translation_base_injective :
    Function.Injective (fun x : Fin d → F => algebraMap F L ∘ x) :=
  fun _ _ he => funext fun i => (algebraMap F L).injective (congrFun he i)


def translationFour (v : Fin 20 → L)
    (T : SectionTranslations W 4 v (fun σ => QuadricWeilGroup.liftGroup σ.toRingHom)) :
    TranslationData W 4 (QuadricWeilGroup.GroupFour F) (QuadricWeilGroup.GroupFour L)
      (Fin 20 → F) (Fin 20 → L) :=
  centralTranslation 2 4 1 (-2) 1 (show (2:ℤ)*1*(-2)+4*1=0 from by decide) (by decide) (by decide) (Or.inr rfl)
    v (QuadricAdelicAction.smul_map (algebraMap F L)) T

def translationFive (v : Fin 50 → L)
    (T : SectionTranslations W 5 v (fun σ => PfaffianWeilGroup.liftGroup σ.toRingHom)) :
    TranslationData W 5 (PfaffianWeilGroup.GroupFive F) (PfaffianWeilGroup.GroupFive L)
      (Fin 50 → F) (Fin 50 → L) :=
  centralTranslation 5 5 2 1 (-2) (show (5:ℤ)*2*1+5*(-2)=0 from by decide) (by decide) (by decide) (Or.inl rfl)
    v (PfaffianAdelicAction.smul_map (algebraMap F L)) T

theorem translation_four_fixed (v : Fin 20 → L)
    (T : SectionTranslations W 4 v (fun σ => QuadricWeilGroup.liftGroup σ.toRingHom))
    (g : QuadricWeilGroup.GroupFour L) (hg : ∀ σ, (translationFour v T).γ σ g = g) :
    g ∈ Set.range (translationFour v T).j :=
  central_fixed 2 4 1 (-2) 1 (by decide) (by decide) (by decide) (Or.inr rfl) g hg

theorem translation_five_fixed (v : Fin 50 → L)
    (T : SectionTranslations W 5 v (fun σ => PfaffianWeilGroup.liftGroup σ.toRingHom))
    (g : PfaffianWeilGroup.GroupFive L) (hg : ∀ σ, (translationFive v T).γ σ g = g) :
    g ∈ Set.range (translationFive v T).j :=
  central_fixed 5 5 2 1 (-2) (by decide) (by decide) (by decide) (Or.inl rfl) g hg

end SelmerRank.HigherSiegel
