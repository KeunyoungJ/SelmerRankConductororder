import SelmerRank.KummerLocalComparison
import SelmerRank.CoordinateChange
import SelmerRank.PairLocalData

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K)

theorem pointChange_galois (σ : GaloisAut K) (P : GeometricPoints (C • W)) :
    pointChangeOver W C (AlgebraicClosure K) (galoisPointMap (C • W) σ P) =
      galoisPointMap W σ (pointChangeOver W C (AlgebraicClosure K) P) :=
  pointChangeOver_map W C σ.toAlgHom P

section Equivariant
variable {V W' : WeierstrassCurve K} (e : GeometricPoints V ≃+ GeometricPoints W')
    (he : ∀ σ P, e (galoisPointMap V σ P) = galoisPointMap W' σ (e P))
    {m : ℕ}

def mapTorsionCocycle (c : TorsionCocycle V m) : TorsionCocycle W' m where
  val := e ∘ c.val
  locallyConstant := c.locallyConstant.comp e
  torsion := fun σ => by simp [← map_nsmul, c.torsion]
  cocycle := fun σ τ => by simp [c.cocycle, he]

include he in
theorem map_coboundary (P : GeometricPoints V) (σ : GaloisAut K) :
    e (coboundary V P σ) = coboundary W' (e P) σ := by simp [coboundary, he]

theorem mapTorsionCocycle_rel {a b : TorsionCocycle V m}
    (h : (torsionCocycleSetoid V m).r a b) :
    (torsionCocycleSetoid W' m).r (mapTorsionCocycle e he a) (mapTorsionCocycle e he b) := by
  obtain ⟨Q,hQ,h⟩ := h
  refine ⟨e Q,by rw [← map_nsmul,hQ,map_zero],fun σ => ?_⟩
  change e (a.val σ) = e (b.val σ) + coboundary W' (e Q) σ
  rw [h σ,map_add,map_coboundary e he]

include he in
theorem symm_equivariant (σ : GaloisAut K) (P : GeometricPoints W') :
    e.symm (galoisPointMap W' σ P) = galoisPointMap V σ (e.symm P) := by
  apply e.injective
  simp [he]

def torsionH1Equiv : TorsionH1 V m ≃ TorsionH1 W' m where
  toFun := Quotient.map (mapTorsionCocycle e he) (fun _ _ => mapTorsionCocycle_rel e he)
  invFun := Quotient.map (mapTorsionCocycle e.symm (symm_equivariant e he))
    (fun _ _ => mapTorsionCocycle_rel e.symm (symm_equivariant e he))
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      refine ⟨0,by simp,fun σ => ?_⟩
      change e.symm (e (a.val σ)) = a.val σ + coboundary V 0 σ
      simp [coboundary]
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      refine ⟨0,by simp,fun σ => ?_⟩
      change e (e.symm (a.val σ)) = a.val σ + coboundary W' 0 σ
      simp [coboundary]

end Equivariant

def changeH1 (m : ℕ) : TorsionH1 (C • W) m ≃ TorsionH1 W m :=
  torsionH1Equiv (pointChangeOver W C (AlgebraicClosure K)) (pointChange_galois W C)

theorem change_localCondition {L : Type} [Field L] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) {m : ℕ}
    (a : TorsionCocycle (C • W) m) :
    LocalKummerCondition (C • W) i a ↔
      LocalKummerCondition W i
        (mapTorsionCocycle (pointChangeOver W C (AlgebraicClosure K)) (pointChange_galois W C) a) := by
  rw [localKummerCondition_iff_coboundary,localKummerCondition_iff_coboundary]
  let f := pointChangeOver W C (AlgebraicClosure L)
  have hmap (P : GeometricPoints (C • W)) :
      f (extensionPointMap (C • W) i P) =
        extensionPointMap W i (pointChangeOver W C (AlgebraicClosure K) P) :=
    pointChangeOver_map W C i P
  have hg (σ : GaloisAut L) (Q : ExtensionGeometricPoints (L:=L) (C • W)) :
      f (extensionGaloisMap (C • W) σ Q) = extensionGaloisMap W σ (f Q) :=
    pointChangeOver_map W C (σ.toAlgHom.restrictScalars K) Q
  constructor
  · rintro ⟨Q,hQ⟩
    refine ⟨f Q,fun σ => ?_⟩
    change extensionPointMap W i (pointChangeOver W C (AlgebraicClosure K) (a.val (restriction i σ))) = _
    rw [← hmap,hQ,map_sub,hg]
  · rintro ⟨Q,hQ⟩
    refine ⟨f.symm Q,fun σ => f.injective ?_⟩
    rw [hmap,map_sub,hg,AddEquiv.apply_symm_apply]
    exact hQ σ

theorem change_localImage {L : Type} [Field L] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) {m : ℕ}
    (a : TorsionH1 (C • W) m) :
    localKummerImage (C • W) i a ↔ localKummerImage W i (changeH1 W C m a) := by
  induction a using Quotient.inductionOn with
  | _ a => exact change_localCondition W C i a

variable [NumberField K]

def selmerChangeEquiv (m : ℕ) : SelmerClasses (C • W) m ≃ SelmerClasses W m :=
  Equiv.subtypeEquiv (changeH1 W C m) (fun a => and_congr
    (forall_congr' fun v => by
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact change_localImage W C (finitePlaceEmbedding v) a)
    (forall_congr' fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact change_localImage W C (infinitePlaceEmbedding v) a))

omit W C in
theorem selmer_card_of_equiv (p q : Pair K) (h : (scale K 2).r p q) (m : ℕ) :
    Nat.card (SelmerClasses (shortCurve p) m) =
      Nat.card (SelmerClasses (shortCurve q) m) := by
  obtain ⟨D,hD⟩ := (short_equiv_iff p q).mpr h
  rw [← hD]
  exact (Nat.card_congr (selmerChangeEquiv (shortCurve p) D m)).symm

omit W C in
theorem selmer_card_pairClass (p : Pair K) (m : ℕ) :
    Nat.card (SelmerClasses (shortCurve p) m) =
      Nat.card (SelmerClasses (shortCurve (pairClass p).out) m) :=
  selmer_card_of_equiv p _ (Quotient.exact (Quotient.out_eq (pairClass p)).symm) m

end SelmerRank
