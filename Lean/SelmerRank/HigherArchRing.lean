import SelmerRank.HigherArchPair
import SelmerRank.HigherLayerRegion

/-! Polynomial tests of mixed archimedean coordinates. Working in
the ring of definable entries avoids expanding the action matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
open QuarticPoint HigherWeilLattice
variable {K : Type} [Field K] [NumberField K] {E : Type} [AddCommGroup E] [Module ℝ E]

def archEval (v : InfinitePlace K) : mixedSpace K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom

theorem archEval_apply (v : InfinitePlace K) (x : mixedSpace K) :
    archEval v x = archCompletionOfMixed v x :=
  CubicWeilLattice.tupleEquiv_mul x v

def complexEval (v : InfinitePlace K) : mixedSpace K →+* ℂ :=
  (Completion.extensionEmbedding v).comp (archEval v)

theorem complexEval_apply (v : InfinitePlace K) (x : mixedSpace K) :
    complexEval v x = archMixedLinear v x := by
  rw [complexEval,RingHom.comp_apply,archEval_apply,archCompletionOfMixed_apply]

def RealEntries (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module ℝ E] :
    Subring (E → mixedSpace K) where
  carrier := {f | ∀ v, RealExpComplex E (fun z => complexEval v (f z))}
  zero_mem' := fun v => by simpa only [Pi.zero_apply,map_zero] using RealExpComplex.const (E:=E) 0
  one_mem' := fun v => by simpa only [Pi.one_apply,map_one] using RealExpComplex.const (E:=E) 1
  neg_mem' := by
    intro f hf v
    simp only [Pi.neg_apply,map_neg]
    exact ⟨by simpa only [Complex.neg_re] using (hf v).1.neg,
      by simpa only [Complex.neg_im] using (hf v).2.neg⟩
  add_mem' := by
    intro f g hf hg v
    simpa only [Pi.add_apply,map_add] using (hf v).add (hg v)
  mul_mem' := by
    intro f g hf hg v
    simpa only [Pi.mul_apply,map_mul] using (hf v).mul (hg v)

def entryValue (z : E) : RealEntries K E →+* mixedSpace K where
  toFun a := a.val z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def entryLinear (l : E →ₗ[ℝ] mixedSpace K) : RealEntries K E :=
  ⟨l,fun v => by
    simp_rw [complexEval_apply]
    exact RealExpComplex.linear ((archMixedLinear v).comp l)⟩

theorem entry_eq (f g : RealEntries K E) :
    RealExpRegion E (fun z => entryValue z f = entryValue z g) := by
  have h : (fun z => entryValue z f = entryValue z g) = fun z =>
      ∀ v, complexEval v (f.val z) = complexEval v (g.val z) := by
    funext z
    apply propext
    refine ⟨fun h v => congrArg (complexEval v) h,fun h => archCompletionOfMixed_ext (fun v => ?_)⟩
    rw [←archEval_apply,←archEval_apply]
    exact (Completion.extensionEmbedding v).injective (h v)
  rw [h]
  refine RealExpRegion.all _ fun v => ?_
  have he : (fun z => complexEval v (f.val z) = complexEval v (g.val z)) = fun z =>
      (complexEval v (f.val z)).re = (complexEval v (g.val z)).re ∧
      (complexEval v (f.val z)).im = (complexEval v (g.val z)).im :=
    funext fun _ => propext Complex.ext_iff
  rw [he]
  exact (RealExpRegion.eq (f.property v).1 (g.property v).1).and
    (RealExpRegion.eq (f.property v).2 (g.property v).2)

theorem entry_norm (f : RealEntries K E) (v : InfinitePlace K) :
    RealExpScalar E (fun z => ‖archEval v (entryValue z f)‖) := by
  have h := (f.property v).norm
  simp_rw [complexEval_apply,archMixedLinear_norm] at h
  simp_rw [archEval_apply,archCompletionOfMixed_norm]
  exact h


variable {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) (RealEntries K E))
    (B : Matrix (Fin n) (Fin n) (RealEntries K E))
    (k : ℕ)

theorem character_region :
    RealExpRegion E (fun z => (A.map (entryValue z)).det * (B.map (entryValue z)).det^k = 1) := by
  have h := entry_eq (A.det * B.det^k) 1
  simp_rw [map_mul,map_pow,map_one,RingHom.map_det] at h
  exact h

theorem bounded_region :
    RealExpRegion E (fun z => ∀ v : InfinitePlace K, ∀ i j,
      ‖archEval v (entryValue z (A i j))‖ ≤ 2) :=
  RealExpRegion.all _ fun v => RealExpRegion.all _ fun i => RealExpRegion.all _ fun j =>
    RealExpRegion.le (entry_norm (A i j) v) (RealExpScalar.const _)

theorem pivot_region (i : Fin m) :
    RealExpRegion E (fun z => ∀ v : InfinitePlace K, 1/2 ≤ ‖archEval v (entryValue z (A i i))‖) :=
  RealExpRegion.all _ fun v => RealExpRegion.le (RealExpScalar.const _) (entry_norm _ v)

theorem matrix_eq_region (B : Matrix (Fin m) (Fin m) (RealEntries K E)) :
    RealExpRegion E (fun z => A.map (entryValue z) = B.map (entryValue z)) := by
  have h : (fun z => A.map (entryValue z) = B.map (entryValue z)) =
      fun z => ∀ i j, entryValue z (A i j) = entryValue z (B i j) := by
    funext z
    exact propext Matrix.ext_iff.symm
  rw [h]
  exact RealExpRegion.all _ fun i => RealExpRegion.all _ fun j => entry_eq _ _


theorem action_region {d : ℕ}
    (L : ∀ R : Type, [CommRing R] → Matrix (Fin m) (Fin m) R → Matrix (Fin n) (Fin n) R →
      Matrix (Fin d) (Fin d) R)
    (hL : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) a b,
      (L R a b).map φ = L S (a.map φ) (b.map φ))
    (x y : Fin d → RealEntries K E) :
    RealExpRegion E (fun z => entryValue z ∘ y = L _ (A.map (entryValue z)) (B.map (entryValue z)) *ᵥ
      (entryValue z ∘ x)) := by
  have he : (fun z => entryValue z ∘ y = L _ (A.map (entryValue z)) (B.map (entryValue z)) *ᵥ
      (entryValue z ∘ x)) = fun z => ∀ i, entryValue z (y i) = entryValue z ((L _ A B *ᵥ x) i) := by
    funext z
    apply propext
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [(entryValue z).map_mulVec,hL]
    rfl
  rw [he]
  exact RealExpRegion.all _ fun i => entry_eq _ _

end SelmerRank.HigherSiegel
