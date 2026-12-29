import SelmerRank.HigherBodyShell
import SelmerRank.InfiniteSelmerChange

/-! Change from the chosen isomorphism-class representative to
the actual short equation of the raw pair, preserving exact order. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherSiegel
variable {K : Type} [Field K] [NumberField K] (m : ℕ)

theorem pair_equiv (p : Pair K) :
    Nonempty (SelmerClasses (shortCurve (pairClass p).out) m ≃+ SelmerClasses (shortCurve p) m) := by
  obtain ⟨D,hD⟩ := (short_equiv_iff p (pairClass p).out).mpr
    (Quotient.exact (Quotient.out_eq (pairClass p)).symm)
  rw [←hD]
  exact ⟨selmerChangeAddEquiv (shortCurve p) D m⟩

def toPair (p : Pair K) :=
  (pair_equiv m p).some

theorem pair_torsion (p : Pair K) (ht : ¬rationalTorsionException m (pairClass p))
    (P : (shortCurve p).toAffine.Point) (hp : m • P = 0) : P = 0 := by
  obtain ⟨e⟩ := pointEquiv_of_scale K pointChangeInput_of_stoll
    (Quotient.exact (Quotient.out_eq (pairClass p)))
  have he : m • e.symm P = 0 := by rw [←map_nsmul,hp,map_zero]
  have hzero : e.symm P = 0 := by
    by_contra hne
    exact ht ⟨e.symm P,hne,he⟩
  exact e.symm.injective (hzero.trans (map_zero e.symm).symm)

variable (hC : LocalConductorInput K) (U : ℝ → IsoClass K → ℝ)
    (c : ClassGroup (𝓞 K)) (S : Finset (FinitePrime K)) (b X Z : ℝ)
    (i : Retained hC m U c S b X Z)

def retainedClass : SelmerClasses (shortCurve i.1.val) m := toPair m i.1.val i.2.val

theorem retained_order : addOrderOf (retainedClass m hC U c S b X Z i) = m := by
  exact (addOrderOf_injective (toPair m i.1.val).toAddMonoidHom
    (toPair m i.1.val).injective i.2.val).trans i.2.property

theorem retained_torsion (P : (shortCurve i.1.val).toAffine.Point) (hp : m • P = 0) : P = 0 :=
  pair_torsion m _ (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.1.property).1).2.1 P hp

def retainedCocycle : TorsionCocycle (shortCurve i.1.val) m :=
  (retainedClass m hC U c S b X Z i).val.out

theorem retained_class :
    cocycleClass (retainedCocycle m hC U c S b X Z i) = (retainedClass m hC U c S b X Z i).val :=
  Quotient.out_eq _

theorem retained_local :
    (∀ v : FinitePrime K, LocalKummerCondition (shortCurve i.1.val)
      (finitePlaceEmbedding v) (retainedCocycle m hC U c S b X Z i)) ∧
    (∀ v : InfinitePlace K, LocalKummerCondition (shortCurve i.1.val)
      (infinitePlaceEmbedding v) (retainedCocycle m hC U c S b X Z i)) := by
  have h := (retainedClass m hC U c S b X Z i).property
  rw [←retained_class] at h
  exact h

theorem retained_nonzero (j : ℕ) (hj : ¬m ∣ j) :
    j • cocycleClass (retainedCocycle m hC U c S b X Z i) ≠ 0 := by
  rw [retained_class]
  intro he
  apply hj
  rw [←retained_order m hC U c S b X Z i]
  apply addOrderOf_dvd_of_nsmul_eq_zero
  exact Subtype.ext he

end SelmerRank.HigherSiegel
