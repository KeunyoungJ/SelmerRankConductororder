import SelmerRank.InfiniteSelmer
import SelmerRank.SelmerDescent

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {G : Type} [AddCommGroup G]

def primaryLayerDown (p a : ℕ) :
    killedSubgroup G (p^(a+1)) →+ killedSubgroup G (p^a) :=
  ((nsmulAddMonoidHom (α:=G) p).comp (killedSubgroup G (p^(a+1))).subtype).codRestrict _
    (fun x => by
      change p^a • (p • x.val) = 0
      rw [← mul_nsmul,← pow_succ']
      exact x.property)

def primaryLayerKernelEquiv (p a : ℕ) :
    (primaryLayerDown (G:=G) p a).ker ≃ killedSubgroup G p where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,by
    change p^(a+1) • x.val = 0
    rw [pow_succ',mul_nsmul,show p • x.val = 0 from x.property]
    simp⟩,Subtype.ext x.property⟩
  left_inv x := by rfl
  right_inv x := rfl

theorem killed_primePower_finite (p : ℕ) [Finite (killedSubgroup G p)] (a : ℕ) :
    Finite (killedSubgroup G (p^a)) := by
  induction a with
  | zero =>
    rw [pow_zero]
    have : Subsingleton (killedSubgroup G 1) := ⟨fun x y => Subtype.ext (by
      have hx : 1 • x.val = 0 := x.property
      have hy : 1 • y.val = 0 := y.property
      simpa only [one_nsmul] using hx.trans hy.symm)⟩
    infer_instance
  | succ a ih =>
    let f := primaryLayerDown (G:=G) p a
    let : Finite (killedSubgroup G (p^a)) := ih
    have hker : Finite f.ker := Finite.of_equiv _ (primaryLayerKernelEquiv (G:=G) p a).symm
    exact (f.finite_iff_finite_ker_range).mpr ⟨hker, inferInstance⟩

theorem killed_primePower_card_le (p : ℕ) [Finite (killedSubgroup G p)] (a : ℕ) :
    Nat.card (killedSubgroup G (p^a)) ≤ (Nat.card (killedSubgroup G p))^a := by
  induction a with
  | zero =>
    rw [pow_zero,pow_zero]
    have : Subsingleton (killedSubgroup G 1) := ⟨fun x y => Subtype.ext (by
      have hx : 1 • x.val = 0 := x.property
      have hy : 1 • y.val = 0 := y.property
      simpa only [one_nsmul] using hx.trans hy.symm)⟩
    rw [Nat.card_unique]
  | succ a ih =>
    let : Finite (killedSubgroup G (p^a)) := killed_primePower_finite p a
    let f := primaryLayerDown (G:=G) p a
    have he := AddSubgroup.card_ker_mul_card_range f
    rw [Nat.card_congr (primaryLayerKernelEquiv (G:=G) p a)] at he
    calc
      _ = Nat.card (killedSubgroup G p)*Nat.card f.range := he.symm
      _ ≤ Nat.card (killedSubgroup G p)*(Nat.card (killedSubgroup G p))^a :=
        Nat.mul_le_mul_left _ ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ih)
      _ = _ := (pow_succ' _ _).symm

variable {K : Type} [Field K] [NumberField K]

theorem primarySha_finite_layer (hC : LocalConductorInput K) (hred : ReductionLawInput K)
    (hI : InertiaRestrictionInput K) (hG : GeometricMultiplicationInput K)
    (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p ≤ 5) (a : ℕ) :
    Finite (killedSubgroup (primarySubgroup (PointSha (shortCurve E.out)) p) (p^a)) := by
  let W := shortCurve E.out
  have hpos := (Fact.out : p.Prime).pos
  let : Finite (SelmerClasses W p) :=
    (uniform_selmer_bounds_of_local_inertia (actualConductorData hC) (fun _ => false) C hf hG
      (actualDivisionFiberCondition hC hred) (localInertiaCriterion_of_restriction hI)).1 p hpos hp E
  let : Finite (killedSubgroup (PointSha W) p) := Finite.of_surjective _ (selmerToShaTorsion_surjective W p (hG E p hpos).1)
  let : Finite (killedSubgroup (PointSha W) (p^a)) := killed_primePower_finite p a
  exact Finite.of_equiv _ (primaryTorsionEquiv (PointSha W) p a)

end SelmerRank
