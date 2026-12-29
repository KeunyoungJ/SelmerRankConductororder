import SelmerRank.SelmerLevels
import Mathlib.GroupTheory.Index

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) (m : ℕ)

/-- Level zero uses all geometric points as coefficients and all local
coboundaries. Its locally trivial subgroup is the point-cohomological Sha. -/
abbrev PointSha := SelmerClasses W 0

def shaTorsion : AddSubgroup (PointSha W) := (nsmulAddMonoidHom (α := PointSha W) m).ker

def selmerToSha : SelmerClasses W m →+ PointSha W := selmerRaise (dvd_zero m)

theorem selmerToSha_killed (a : SelmerClasses W m) : m • selmerToSha W m a = 0 := by
  rw [← map_nsmul,selmer_level_kills,map_zero]

def selmerToShaTorsion : SelmerClasses W m →+ shaTorsion W m :=
  (selmerToSha W m).codRestrict _ (selmerToSha_killed W m)

theorem selmerToShaTorsion_surjective
    (hdiv : ∀ Q : GeometricPoints W, ∃ P, m • P = Q) :
    Function.Surjective (selmerToShaTorsion W m) := by
  intro a
  have ha : m • a.val.val = 0 := congrArg Subtype.val a.property
  let c := a.val.val.out
  have hc : cocycleClass c = a.val.val := Quotient.out_eq _
  rw [← hc,← cocycleClass_nsmul,cocycleClass_eq_zero] at ha
  obtain ⟨Q,_,hQ⟩ := ha
  obtain ⟨P,hP⟩ := hdiv Q
  let b : TorsionCocycle W m :=
    ⟨fun σ => c.val σ - coboundary W P σ,
    (c.locallyConstant.prodMk ((galoisPointMap_locallyConstant W P).comp (·-P))).comp (fun p => p.1-p.2),
    fun σ => by
      rw [nsmul_sub,← cocycle_val_nsmul,hQ σ]
      unfold coboundary
      rw [nsmul_sub,← map_nsmul,hP,sub_self],
    fun σ τ => by simp only [c.cocycle,coboundary,galoisPointMap_mul,map_sub]; abel⟩
  have hclass : levelRaise (dvd_zero m) (cocycleClass b) = a.val.val := by
    rw [← hc]
    symm
    apply Quotient.sound
    refine ⟨P,by simp,fun σ => ?_⟩
    change c.val σ = c.val σ-coboundary W P σ+coboundary W P σ
    abel
  have hloc : (∀ v : FinitePrime K, localKummerImage W (finitePlaceEmbedding v) (cocycleClass b)) ∧
      (∀ v : NumberField.InfinitePlace K, localKummerImage W (infinitePlaceEmbedding v) (cocycleClass b)) := by
    constructor
    · intro v
      let : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
      apply (localImage_raise (finitePlaceEmbedding v) (dvd_zero m) (cocycleClass b)).mp
      rw [hclass]
      exact a.val.property.1 v
    · intro v
      let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K _).injective
      apply (localImage_raise (infinitePlaceEmbedding v) (dvd_zero m) (cocycleClass b)).mp
      rw [hclass]
      exact a.val.property.2 v
  exact ⟨⟨cocycleClass b,hloc⟩,Subtype.ext (Subtype.ext hclass)⟩

theorem kummerToSelmer_sha_zero (h : DivisionPointInput W m) (x : DivisionQuotient W.toAffine.Point m) :
    selmerToSha W m (kummerToSelmer W h x) = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ P =>
    apply Subtype.ext
    change cocycleClass (cocycleRaise (dvd_zero m) (kummerCocycle W P _ _)) = 0
    rw [cocycleClass_eq_zero]
    exact ⟨divisionPoint W h P,by simp,fun _ => rfl⟩

theorem sha_zero_mem_kummer (h : DivisionPointInput W m)
    (a : SelmerClasses W m) (ha : selmerToSha W m a = 0) :
    ∃ x : DivisionQuotient W.toAffine.Point m, kummerToSelmer W h x = a := by
  let c := a.val.out
  have hc : cocycleClass c = a.val := Quotient.out_eq _
  have hz := congrArg Subtype.val ha
  change levelRaise (dvd_zero m) a.val = 0 at hz
  rw [← hc] at hz
  change cocycleClass (cocycleRaise (dvd_zero m) c) = 0 at hz
  obtain ⟨Q,_,hQ⟩ := (cocycleClass_eq_zero _).mp hz
  change ∀ σ, c.val σ = coboundary W Q σ at hQ
  have hf : ∀ σ, galoisPointMap W σ (m • Q) = m • Q := by
    intro σ
    apply sub_eq_zero.mp
    rw [map_nsmul,← nsmul_sub]
    change m • coboundary W Q σ = 0
    rw [← hQ]
    exact c.torsion σ
  obtain ⟨P,hP⟩ := (rationalPointMap_range_iff_fixed W (m • Q)).mpr hf
  refine ⟨QuotientAddGroup.mk P,Subtype.ext ?_⟩
  change kummerClass W h P = a.val
  rw [kummerClass_eq_of_lift W h P Q hP.symm,← hc]
  apply Quotient.sound
  exact ⟨0,by simp,fun σ => by
    change coboundary W Q σ = c.val σ + coboundary W 0 σ
    rw [hQ σ]
    simp [coboundary]⟩

def kummerKernelEquiv (h : DivisionPointInput W m) :
    DivisionQuotient W.toAffine.Point m ≃ (selmerToShaTorsion W m).ker :=
  Equiv.ofBijective (fun x => ⟨kummerToSelmer W h x,Subtype.ext (kummerToSelmer_sha_zero W m h x)⟩)
    ⟨fun _ _ he => kummerToSelmer_injective W h (congrArg Subtype.val he),
      fun a => by
        obtain ⟨x,hx⟩ := sha_zero_mem_kummer W m h a.val (congrArg Subtype.val a.property)
        exact ⟨x,Subtype.ext hx⟩⟩

theorem selmer_card_kummer_sha (hdiv : ∀ Q : GeometricPoints W, ∃ P, m • P = Q) :
    Nat.card (SelmerClasses W m) =
      Nat.card (DivisionQuotient W.toAffine.Point m) * Nat.card (shaTorsion W m) := by
  let h : DivisionPointInput W m := fun P => hdiv (rationalPointMap W P)
  rw [Nat.card_congr (kummerKernelEquiv W m h),
    AddSubgroup.card_ker_mul_card_of_surjective (selmerToShaTorsion_surjective W m hdiv)]

end SelmerRank
