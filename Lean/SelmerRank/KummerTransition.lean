import SelmerRank.InfiniteSelmer
import SelmerRank.PrimaryDecomposition

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {G : Type} [AddCommGroup G] (p : ℕ)

def divisionPowMap (i j : ℕ) (h : i ≤ j) :
    DivisionQuotient G (p^i) →ₗ[ℤ] DivisionQuotient G (p^j) :=
  (QuotientAddGroup.map _ _ (nsmulAddMonoidHom (α:=G) (p^(j-i))) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨x,?_⟩
    change p^j • x = p^(j-i) • (p^i • x)
    rw [← mul_nsmul,← pow_add,show i+(j-i)=j by omega])).toIntLinearMap

theorem divisionPowMap_mk (i j : ℕ) (h : i ≤ j) (x : G) :
    divisionPowMap p i j h (QuotientAddGroup.mk x) = QuotientAddGroup.mk (p^(j-i) • x) := rfl

instance divisionPow_directed : DirectedSystem (fun i : ℕ => DivisionQuotient G (p^i))
    (divisionPowMap p · · ·) where
  map_self := by
    intro i x
    induction x using QuotientAddGroup.induction_on with
    | _ x => rw [divisionPowMap_mk,Nat.sub_self,pow_zero,one_nsmul]
  map_map := by
    intro k j i hij hjk x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      rw [divisionPowMap_mk,divisionPowMap_mk,divisionPowMap_mk,← mul_nsmul,← pow_add,
        show j-i+(k-j)=k-i by omega]

abbrev DivisionLimit (G : Type) [AddCommGroup G] (p : ℕ) :=
  DirectLimit (fun i => DivisionQuotient G (p^i)) (divisionPowMap p)

def divisionLimitOf (i : ℕ) : DivisionQuotient G (p^i) →ₗ[ℤ] DivisionLimit G p :=
  DirectLimit.Module.of ℤ ℕ _ (divisionPowMap p) i

theorem divisionLimitOf_map (i j : ℕ) (h : i ≤ j) (x : DivisionQuotient G (p^i)) :
    divisionLimitOf p j (divisionPowMap p i j h x) = divisionLimitOf p i x :=
  DirectLimit.Module.of_f

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

omit [NumberField K] in
theorem kummerClass_add {m : ℕ} (h : DivisionPointInput W m) (P Q : W.toAffine.Point) :
    kummerClass W h (P+Q) = kummerClass W h P + kummerClass W h Q := by
  have hdiv : m • (divisionPoint W h P+divisionPoint W h Q) = rationalPointMap W (P+Q) := by
    rw [nsmul_add,divisionPoint_spec,divisionPoint_spec,map_add]
  rw [kummerClass_eq_of_lift W h (P+Q) _ hdiv]
  change cocycleClass (kummerCocycle W (P+Q) _ hdiv) =
    cocycleClass (kummerCocycle W P _ _) + cocycleClass (kummerCocycle W Q _ _)
  rw [← cocycleClass_add]
  congr 1
  apply TorsionCocycle.ext
  intro σ
  exact coboundary_add W _ _ σ

def kummerToSelmerHom {m : ℕ} (h : DivisionPointInput W m) :
    DivisionQuotient W.toAffine.Point m →+ SelmerClasses W m where
  toFun := kummerToSelmer W h
  map_add' x y := by
    induction x using QuotientAddGroup.induction_on with
    | _ P =>
      induction y using QuotientAddGroup.induction_on with
      | _ Q =>
        apply Subtype.ext
        exact kummerClass_add W h P Q
  map_zero' := by
    apply Subtype.ext
    change kummerClass W h 0 = 0
    have h0 : m • (0 : GeometricPoints W) = rationalPointMap W 0 := by simp
    rw [kummerClass_eq_of_lift W h 0 0 h0]
    exact cocycleClass_zero (W:=W) (m:=m)

omit [NumberField K] in
theorem kummerClass_pow_transition (i j : ℕ) (hij : i ≤ j)
    (hi : DivisionPointInput W (p^i)) (hj : DivisionPointInput W (p^j)) (P : W.toAffine.Point) :
    levelRaise (pow_dvd_pow p hij) (kummerClass W hi P) =
      kummerClass W hj (p^(j-i) • P) := by
  have hdiv : p^j • divisionPoint W hi P = rationalPointMap W (p^(j-i) • P) := by
    rw [← show i+(j-i)=j by omega,pow_add,mul_nsmul,divisionPoint_spec,map_nsmul]
    congr 2
    omega
  rw [kummerClass_eq_of_lift W hj _ _ hdiv]
  rfl

theorem kummerToSelmer_pow_transition (i j : ℕ) (hij : i ≤ j)
    (hi : DivisionPointInput W (p^i)) (hj : DivisionPointInput W (p^j))
    (x : DivisionQuotient W.toAffine.Point (p^i)) :
    selmerPowMap W p i j hij (kummerToSelmer W hi x) =
      kummerToSelmer W hj (divisionPowMap p i j hij x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ P =>
    rw [divisionPowMap_mk]
    apply Subtype.ext
    exact kummerClass_pow_transition p W i j hij hi hj P

def infiniteKummer (hdiv : ∀ i : ℕ, DivisionPointInput W (p^i)) :
    DivisionLimit W.toAffine.Point p →ₗ[ℤ] InfiniteSelmer W p :=
  DirectLimit.Module.lift ℤ ℕ _ (divisionPowMap p)
    (fun i => (infiniteSelmerOf W p i).comp ((kummerToSelmerHom W (hdiv i)).toIntLinearMap))
    (fun i j hij x => by
      change infiniteSelmerOf W p j (kummerToSelmer W (hdiv j) (divisionPowMap p i j hij x)) =
        infiniteSelmerOf W p i (kummerToSelmer W (hdiv i) x)
      rw [← kummerToSelmer_pow_transition p W i j hij (hdiv i) (hdiv j)]
      exact DirectLimit.Module.of_f)

theorem infiniteKummer_of (hdiv : ∀ i : ℕ, DivisionPointInput W (p^i))
    (i : ℕ) (x : DivisionQuotient W.toAffine.Point (p^i)) :
    infiniteKummer p W hdiv (divisionLimitOf p i x) =
      infiniteSelmerOf W p i (kummerToSelmer W (hdiv i) x) := rfl

theorem infiniteKummer_injective (hdiv : ∀ i : ℕ, DivisionPointInput W (p^i)) :
    Function.Injective (infiniteKummer p W hdiv) := by
  intro x y
  induction x,y using DirectLimit.induction₂ with
  | _ i x y =>
    change infiniteKummer p W hdiv (divisionLimitOf p i x) =
      infiniteKummer p W hdiv (divisionLimitOf p i y) → _
    rw [infiniteKummer_of,infiniteKummer_of]
    intro he
    obtain ⟨j,hij,hij',hmap⟩ := Quotient.exact he
    apply Quotient.sound
    refine ⟨j,hij,hij',?_⟩
    rw [kummerToSelmer_pow_transition p W i j hij (hdiv i) (hdiv j),
      kummerToSelmer_pow_transition p W i j hij' (hdiv i) (hdiv j)] at hmap
    exact kummerToSelmer_injective W (hdiv j) hmap

theorem infiniteKummer_range (hdiv : ∀ i : ℕ, DivisionPointInput W (p^i)) :
    (infiniteKummer p W hdiv).range = (infiniteSelmerToPrimarySha W p).ker := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    induction x using DirectLimit.induction with
    | _ i x =>
      change infiniteSelmerToPrimarySha W p (infiniteKummer p W hdiv (divisionLimitOf p i x)) = 0
      rw [infiniteKummer_of]
      exact (infiniteSelmer_kernel W p hdiv _).mpr ⟨i,x,rfl⟩
  · intro h
    obtain ⟨i,x,hx⟩ := (infiniteSelmer_kernel W p hdiv a).mp h
    exact ⟨divisionLimitOf p i x,(infiniteKummer_of p W hdiv i x).trans hx.symm⟩

end SelmerRank
