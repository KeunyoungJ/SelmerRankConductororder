import SelmerRank.HigherArchUnitDet

/-! A ring-polynomial expression for the two torus coordinates and the
normalized local matrix pair. The first block is always the span block. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open Matrix TrivSqZeroExt
open scoped Classical
namespace SelmerRank.HigherSiegel
open HigherWeilDerivative HigherWeilJet
variable {F : Type} [NontriviallyNormedField F] {m n d : ℕ}

abbrev Block (m n : ℕ) := (Fin m × Fin m) ⊕ (Fin n × Fin n)

def packBlock {R : Type} (e : Axis d ≃ Block m n)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) (i : Axis d) :=
  Sum.elim (fun p => A p.1 p.2) (fun p => B p.1 p.2) (e i)

theorem packBlock_surjective {R : Type} (e : Axis d ≃ Block m n) :
    Function.Surjective (fun z : Matrix (Fin m) (Fin m) R × Matrix (Fin n) (Fin n) R =>
      packBlock e z.1 z.2) := by
  intro x
  refine ⟨(fun i j => x (e.symm (.inl (i,j))),fun i j => x (e.symm (.inr (i,j)))),?_⟩
  funext i
  dsimp only [packBlock]
  cases h : e i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> rw [← h,e.symm_apply_apply]

def torusBase (d : ℕ) : Axis d → F := Sum.elim 0 (fun _ => 1)

def torusCoord {R : Type} [CommRing R] (e : Axis d ≃ Block m n)
    (a b c : R) (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :=
  packBlock e (c • (diagonal (fun i => if i.val = 0 then a else 1) * A)) (b • B)

theorem torusCoord_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (e : Axis d ≃ Block m n)
    (a b c : R) (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    f ∘ torusCoord e a b c A B = torusCoord e (f a) (f b) (f c) (A.map f) (B.map f) := by
  funext i
  simp only [Function.comp_apply,torusCoord,packBlock]
  cases e i <;> simp [Matrix.mul_apply,Matrix.diagonal_apply,apply_ite f]


def dualOne {R : Type} [CommRing R] (x : R) : TrivSqZeroExt R R := ⟨1,x⟩

theorem torusCoord_dual {R : Type} [CommRing R] (e : Axis d ≃ Block m n)
    (a b : R) (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (hm : 0 < m) :
    (fun i => (torusCoord e (dualOne a) (dualOne b) (dualOne (-2*b)) (dualMatrix 1 A) (dualMatrix 1 B) i).snd) =
      packBlock e (A + a • Matrix.single ⟨0,hm⟩ ⟨0,hm⟩ 1 + b • ((-2 : R) • 1)) (B + b • 1) := by
  funext i
  simp only [torusCoord,packBlock]
  cases e i with
  | inl p =>
    simp only [Sum.elim_inl,Matrix.smul_apply,smul_eq_mul]
    have he : (p.1.val = 0) ↔ p.1 = ⟨0,hm⟩ := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    rw [Matrix.diagonal_mul,ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)]
    rw [TrivSqZeroExt.snd_mul,TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul]
    by_cases hw : p.1 = p.2
    · rw [hw]
      by_cases hv : p.2 = ⟨0,hm⟩ <;>
        simp [hv,Ne.symm,dualOne,dualMatrix,smul_eq_mul] <;> ring
    · by_cases hv : p.1 = ⟨0,hm⟩ <;>
        simp [hv,hw,Matrix.single_apply,dualOne,dualMatrix,Matrix.one_apply,smul_eq_mul,
          MulOpposite.smul_eq_mul_unop] <;> grind
  | inr p =>
    simp only [Sum.elim_inr,Matrix.smul_apply,smul_eq_mul]
    rw [TrivSqZeroExt.snd_mul]
    simp [dualOne,dualMatrix,smul_eq_mul,MulOpposite.smul_eq_mul_unop,mul_comm]

end SelmerRank.HigherSiegel
