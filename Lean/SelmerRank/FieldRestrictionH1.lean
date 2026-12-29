import SelmerRank.QuadraticExtensionPoints

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (m : ℕ)

theorem restriction_continuous : Continuous (restriction i) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := i.toAlgebra
  exact (Field.absoluteGaloisGroup.mapOfAlgebra K L).continuous

def restrictionPointMap : GeometricPoints W →+ GeometricPoints (W⁄L) :=
  (extensionPointBaseChangeEquiv W).toAddMonoidHom.comp (extensionPointMap W i)

theorem restrictionPointMap_equivariant (σ : GaloisAut L) (P : GeometricPoints W) :
    restrictionPointMap W i (galoisPointMap W (restriction i σ) P) =
      galoisPointMap (W⁄L) σ (restrictionPointMap W i P) := by
  change extensionPointBaseChangeEquiv W (extensionPointMap W i (galoisPointMap W (restriction i σ) P)) = _
  rw [extensionPointMap_equivariant,extensionPointBaseChangeEquiv_galois]
  rfl

def fieldRestrictCocycle (c : TorsionCocycle W m) : TorsionCocycle (W⁄L) m where
  val σ := restrictionPointMap W i (c.val (restriction i σ))
  locallyConstant := (c.locallyConstant.comp_continuous (restriction_continuous i)).comp _
  torsion σ := by rw [← map_nsmul,c.torsion,map_zero]
  cocycle σ τ := by rw [map_mul,c.cocycle,map_add,restrictionPointMap_equivariant]

theorem fieldRestrictCocycle_rel {a b : TorsionCocycle W m}
    (h : (torsionCocycleSetoid W m).r a b) :
    (torsionCocycleSetoid (W⁄L) m).r (fieldRestrictCocycle W i m a) (fieldRestrictCocycle W i m b) := by
  obtain ⟨Q,hQ,hc⟩ := h
  refine ⟨restrictionPointMap W i Q,by rw [← map_nsmul,hQ,map_zero],?_⟩
  intro σ
  change restrictionPointMap W i (a.val (restriction i σ)) =
    restrictionPointMap W i (b.val (restriction i σ)) + coboundary (W⁄L) (restrictionPointMap W i Q) σ
  rw [hc,coboundary,coboundary,map_add,map_sub,restrictionPointMap_equivariant]

def fieldRestrictH1 : TorsionH1 W m →+ TorsionH1 (W⁄L) m where
  toFun := Quotient.map (fieldRestrictCocycle W i m) (fun _ _ => fieldRestrictCocycle_rel W i m)
  map_zero' := by
    change cocycleClass (fieldRestrictCocycle W i m 0) = 0
    have he : fieldRestrictCocycle W i m 0 = 0 := TorsionCocycle.ext (fun σ => by
      change restrictionPointMap W i 0 = 0
      exact map_zero _)
    rw [he,cocycleClass_zero]
  map_add' a b := by
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        change cocycleClass (fieldRestrictCocycle W i m (a+b)) =
          cocycleClass (fieldRestrictCocycle W i m a)+cocycleClass (fieldRestrictCocycle W i m b)
        rw [← cocycleClass_add]
        congr 1
        exact TorsionCocycle.ext (fun σ => by
          change restrictionPointMap W i (a.val (restriction i σ)+b.val (restriction i σ)) = _
          exact map_add _ _ _)

theorem fieldRestrictH1_class (c : TorsionCocycle W m) :
    fieldRestrictH1 W i m (cocycleClass c) = cocycleClass (fieldRestrictCocycle W i m c) := rfl

theorem fieldRestrictH1_raise (n : ℕ) (h : m ∣ n) (a : TorsionH1 W m) :
    fieldRestrictH1 W i n (levelRaise h a) = levelRaise h (fieldRestrictH1 W i m a) := by
  induction a using Quotient.inductionOn with
  | _ a => rfl

theorem localImage_iff_fieldRestrict_zero [CharZero L] (a : TorsionH1 W m) :
    localKummerImage W i a ↔ fieldRestrictH1 W i 0 (levelRaise (dvd_zero m) a) = 0 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change LocalKummerCondition W i a ↔
      cocycleClass (fieldRestrictCocycle W i 0 (cocycleRaise (dvd_zero m) a)) = 0
    rw [localKummerCondition_iff_coboundary,cocycleClass_eq_zero]
    constructor
    · rintro ⟨Q,hQ⟩
      refine ⟨extensionPointBaseChangeEquiv W Q,zero_nsmul _,fun σ => ?_⟩
      change extensionPointBaseChangeEquiv W (extensionPointMap W i (a.val (restriction i σ))) =
        galoisPointMap (W⁄L) σ (extensionPointBaseChangeEquiv W Q)-extensionPointBaseChangeEquiv W Q
      rw [hQ,map_sub,extensionPointBaseChangeEquiv_galois]
    · rintro ⟨Q,_,hQ⟩
      refine ⟨(extensionPointBaseChangeEquiv W).symm Q,fun σ => ?_⟩
      apply (extensionPointBaseChangeEquiv W).injective
      rw [map_sub,extensionPointBaseChangeEquiv_galois,AddEquiv.apply_symm_apply]
      exact hQ σ

end SelmerRank
