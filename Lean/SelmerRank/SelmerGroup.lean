import SelmerRank.SelmerChange
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.GroupTheory.Index

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable {K : Type} [Field K] {W : WeierstrassCurve K} {m : ℕ}

@[ext] theorem TorsionCocycle.ext {a b : TorsionCocycle W m}
    (h : ∀ σ, a.val σ = b.val σ) : a = b := by
  cases a
  cases b
  congr
  exact funext h

instance : Zero (TorsionCocycle W m) := ⟨⟨fun _ => 0,IsLocallyConstant.const _,by simp,by simp⟩⟩

instance : Add (TorsionCocycle W m) := ⟨fun a b =>
  ⟨fun σ => a.val σ + b.val σ,(a.locallyConstant.prodMk b.locallyConstant).comp (fun p => p.1+p.2),
    by simp [nsmul_add,a.torsion,b.torsion],
    fun σ τ => by rw [a.cocycle,b.cocycle,map_add]; abel⟩⟩

instance : Neg (TorsionCocycle W m) := ⟨fun a =>
  ⟨fun σ => -a.val σ,a.locallyConstant.comp Neg.neg,by simp [a.torsion],
    by intro σ τ; simp [a.cocycle]; abel⟩⟩

instance : Sub (TorsionCocycle W m) := ⟨fun a b => a + -b⟩

instance : SMul ℕ (TorsionCocycle W m) := ⟨fun n a =>
  ⟨fun σ => n • a.val σ,a.locallyConstant.comp (n • ·),
    by intro σ; rw [smul_comm,a.torsion]; simp,
    by simp [a.cocycle,nsmul_add, map_nsmul]⟩⟩

instance : SMul ℤ (TorsionCocycle W m) := ⟨fun n a =>
  ⟨fun σ => n • a.val σ,a.locallyConstant.comp (n • ·),
    by intro σ; rw [smul_comm,a.torsion]; exact zsmul_zero n,
    by simp [a.cocycle,zsmul_add,map_zsmul]⟩⟩

instance : AddCommGroup (TorsionCocycle W m) :=
  Function.Injective.addCommGroup (fun c : TorsionCocycle W m => c.val)
    (fun _ _ h => TorsionCocycle.ext (congrFun h)) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem cocycle_val_zero (σ : GaloisAut K) : (0 : TorsionCocycle W m).val σ = 0 := rfl
@[simp] theorem cocycle_val_add (a b : TorsionCocycle W m) (σ : GaloisAut K) :
    (a+b).val σ = a.val σ+b.val σ := rfl
@[simp] theorem cocycle_val_neg (a : TorsionCocycle W m) (σ : GaloisAut K) :
    (-a).val σ = -a.val σ := rfl
@[simp] theorem cocycle_val_nsmul (n : ℕ) (a : TorsionCocycle W m) (σ : GaloisAut K) :
    (n • a).val σ = n • a.val σ := rfl

theorem cocycle_level_kills (a : TorsionCocycle W m) : m • a = 0 :=
  TorsionCocycle.ext a.torsion

def torsionCocycleCon (W : WeierstrassCurve K) (m : ℕ) : AddCon (TorsionCocycle W m) where
  toSetoid := torsionCocycleSetoid W m
  add' := by
    rintro a b c d ⟨P,hP,h1⟩ ⟨Q,hQ,h2⟩
    refine ⟨P+Q,by simp [nsmul_add,hP,hQ],fun σ => ?_⟩
    simp only [cocycle_val_add,coboundary_add,h1 σ,h2 σ]
    abel

instance (W : WeierstrassCurve K) (m : ℕ) : AddCommGroup (TorsionH1 W m) :=
  (torsionCocycleCon W m).addCommGroup

def cocycleClass (a : TorsionCocycle W m) : TorsionH1 W m := Quotient.mk _ a

@[simp] theorem cocycleClass_zero : cocycleClass (0 : TorsionCocycle W m) = 0 := rfl
@[simp] theorem cocycleClass_add (a b : TorsionCocycle W m) :
    cocycleClass (a+b) = cocycleClass a + cocycleClass b := rfl
@[simp] theorem cocycleClass_neg (a : TorsionCocycle W m) :
    cocycleClass (-a) = -cocycleClass a := rfl
@[simp] theorem cocycleClass_nsmul (n : ℕ) (a : TorsionCocycle W m) :
    cocycleClass (n • a) = n • cocycleClass a := rfl

theorem torsionH1_level_kills (a : TorsionH1 W m) : m • a = 0 := by
  induction a using Quotient.inductionOn with
  | _ a => change m • cocycleClass a = 0; rw [← cocycleClass_nsmul,cocycle_level_kills,cocycleClass_zero]

theorem cocycleClass_eq_zero (a : TorsionCocycle W m) :
    cocycleClass a = 0 ↔ ∃ Q : GeometricPoints W, m • Q = 0 ∧ ∀ σ, a.val σ = coboundary W Q σ := by
  change Quotient.mk (torsionCocycleSetoid W m) a = Quotient.mk _ 0 ↔ _
  rw [Quotient.eq]
  change (∃ Q, m • Q = 0 ∧ ∀ σ, a.val σ = (0 : TorsionCocycle W m).val σ + coboundary W Q σ) ↔ _
  simp

section Local
variable {L : Type} [Field L] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

theorem localImage_zero : localKummerImage W i (0 : TorsionH1 W m) := by
  change LocalKummerCondition W i (0 : TorsionCocycle W m)
  rw [localKummerCondition_iff_coboundary]
  exact ⟨0,by simp⟩

theorem localImage_add {a b : TorsionH1 W m}
    (ha : localKummerImage W i a) (hb : localKummerImage W i b) : localKummerImage W i (a+b) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      change LocalKummerCondition W i a at ha
      change LocalKummerCondition W i b at hb
      change LocalKummerCondition W i (a+b)
      rw [localKummerCondition_iff_coboundary] at ha hb ⊢
      obtain ⟨P,hP⟩ := ha
      obtain ⟨Q,hQ⟩ := hb
      refine ⟨P+Q,fun σ => ?_⟩
      simp only [cocycle_val_add,map_add,hP,hQ]
      abel

theorem localImage_neg {a : TorsionH1 W m}
    (ha : localKummerImage W i a) : localKummerImage W i (-a) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change LocalKummerCondition W i a at ha
    change LocalKummerCondition W i (-a)
    rw [localKummerCondition_iff_coboundary] at ha ⊢
    obtain ⟨P,hP⟩ := ha
    exact ⟨-P,fun σ => by simp [hP,neg_sub]; abel⟩
end Local

variable [NumberField K]

def selmerSubgroup (W : WeierstrassCurve K) (m : ℕ) : AddSubgroup (TorsionH1 W m) where
  carrier := {a | (∀ v : FinitePrime K, localKummerImage W (finitePlaceEmbedding v) a) ∧
    (∀ v : NumberField.InfinitePlace K, localKummerImage W (infinitePlaceEmbedding v) a)}
  zero_mem' := ⟨fun v => by
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact localImage_zero _,fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact localImage_zero _⟩
  add_mem' := fun ha hb => ⟨fun v => by
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact localImage_add _ (ha.1 v) (hb.1 v),fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact localImage_add _ (ha.2 v) (hb.2 v)⟩
  neg_mem' := fun ha => ⟨fun v => by
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact localImage_neg _ (ha.1 v),fun v => by
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      exact localImage_neg _ (ha.2 v)⟩

instance (W : WeierstrassCurve K) (m : ℕ) : AddCommGroup (SelmerClasses W m) :=
  (selmerSubgroup W m).toAddCommGroup

theorem selmer_level_kills (a : SelmerClasses W m) : m • a = 0 :=
  Subtype.ext (torsionH1_level_kills a.val)

end SelmerRank
