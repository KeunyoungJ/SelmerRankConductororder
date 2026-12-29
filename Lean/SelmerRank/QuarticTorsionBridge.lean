import SelmerRank.QuarticTrivialStabilizer
import SelmerRank.TwoTorsionCoordinates
import SelmerRank.ProjectiveLineGalois
import SelmerRank.GeometricTwoTorsionCard
import SelmerRank.OrbitAveraging

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup WeierstrassCurve MulOpposite
open scoped Classical NumberField MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem pair_trivialQuartic_nonsingular (p : Pair K) :
    (trivialQuartic p.val.1 p.val.2).nonsingular := by
  change 4*(trivialQuartic p.val.1 p.val.2).I^3-(trivialQuartic p.val.1 p.val.2).J^2≠0
  rw [(trivialQuartic_invariants _ _).1,(trivialQuartic_invariants _ _).2]
  have he : 4*(-48*p.val.1)^3-(-1728*p.val.2)^2 =
      -110592*(4*p.val.1^3+27*p.val.2^2) := by ring
  rw [he]
  exact mul_ne_zero (by norm_num) p.property

/-- The branch point of a rational two-torsion point, including zero. -/
def shortTwoTorsionBranch (p : Pair K) :
    {P : (shortCurve p).toAffine.Point // 2 • P=0}→
      (trivialQuartic p.val.1 p.val.2).projectiveRoots
  | ⟨.zero,_⟩=>⟨projectiveInfinity K,(BinaryQuartic.mem_projectiveRoots_infinity _).mpr rfl⟩
  | ⟨.some x y h,ht⟩=>⟨projectiveAffine x,by
    have hy : y=0 := by
      rw [twoTorsion_y_eq (shortCurve p) h ht]
      simp [shortCurve]
    have he := (Affine.equation_iff _ _).mp h.1
    simp [shortCurve,hy] at he
    rw [trivialQuartic_mem_affine,Multiset.mem_toFinset,
      Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _)]
    change (cubicRootsPoly p.val.1 p.val.2).eval x=0
    rw [cubicRootsPoly_eval,←he]⟩

theorem shortTwoTorsionBranch_bijective (p : Pair K) :
    Function.Bijective (shortTwoTorsionBranch p) := by
  constructor
  · rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h =>
        exact (projectiveInfinity_ne_affine x (congrArg Subtype.val he)).elim
    | some x y h =>
      cases Q with
      | zero =>
        exact (projectiveInfinity_ne_affine x (congrArg Subtype.val he).symm).elim
      | some u v h' =>
        have hx : x=u := projectiveAffine_injective (congrArg Subtype.val he)
        have hy : y=v := by
          rw [twoTorsion_y_eq (shortCurve p) h hP,twoTorsion_y_eq (shortCurve p) h' hQ,hx]
        exact Subtype.ext (Affine.Point.some.injEq .. |>.mpr ⟨hx,hy⟩)
  · intro q
    rcases projectivePoint_eq_infinity_or_affine q.val with h|⟨x,h⟩
    · exact ⟨⟨0,by simp⟩,Subtype.ext h.symm⟩
    · have hx := q.property
      rw [h,trivialQuartic_mem_affine,Multiset.mem_toFinset,
        Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _)] at hx
      change (cubicRootsPoly p.val.1 p.val.2).eval x=0 at hx
      rw [cubicRootsPoly_eval] at hx
      have he : (shortCurve p).toAffine.Equation x 0 := by
        apply (Affine.equation_iff _ _).mpr
        simpa [shortCurve] using hx.symm
      let hn := Affine.equation_iff_nonsingular.mp he
      refine ⟨⟨Affine.Point.some x 0 hn,?_⟩,Subtype.ext h.symm⟩
      rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
      simp [Affine.negY,shortCurve]

/-- Exact rational cardinality of the canonical quartic stabilizer.
The two bijections use the same branch point and preserve zero. -/
def trivialQuarticRationalTorsionEquiv (p : Pair K) :
    MulAction.stabilizer (PGL(Fin 2,K))ᵐᵒᵖ (trivialQuartic p.val.1 p.val.2) ≃
      {P : (shortCurve p).toAffine.Point // 2 • P=0} :=
  (Equiv.ofBijective _ (trivialQuarticStabilizerRoot_bijective _ _
      (pair_trivialQuartic_nonsingular p))).trans
    (Equiv.ofBijective _ (shortTwoTorsionBranch_bijective p)).symm

theorem trivialQuarticRationalStabilizer_card (p : Pair K) :
    Nat.card (MulAction.stabilizer (PGL(Fin 2,K))ᵐᵒᵖ (trivialQuartic p.val.1 p.val.2)) =
      Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0} :=
  Nat.card_congr (trivialQuarticRationalTorsionEquiv p)


section Geometric
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L

def geometricCanonicalQuartic (p : Pair K) : BinaryQuartic L :=
  trivialQuartic (j p.val.1) (j p.val.2)

theorem geometricCanonicalQuartic_nonsingular (p : Pair K) :
    (geometricCanonicalQuartic p).nonsingular := by
  rw [geometricCanonicalQuartic,←trivialQuartic_map]
  exact (BinaryQuartic.map_nonsingular _ j).mpr (pair_trivialQuartic_nonsingular p)

/-- Geometric two-torsion points and the canonical four branch
points, using the actual base-changed short model. -/
def geometricTwoTorsionBranch (p : Pair K) :
    GeometricTorsion (shortCurve p) 2→(geometricCanonicalQuartic p).projectiveRoots
  | ⟨.zero,_⟩=>⟨projectiveInfinity L,(BinaryQuartic.mem_projectiveRoots_infinity _).mpr rfl⟩
  | ⟨.some x y h,ht⟩=>⟨projectiveAffine x,by
    have hy : y=0 := by
      rw [twoTorsion_y_eq ((shortCurve p)⁄L) h ht]
      simp [shortCurve]
    have he := (Affine.equation_iff _ _).mp h.1
    simp [shortCurve,hy] at he
    rw [geometricCanonicalQuartic,trivialQuartic_mem_affine,Multiset.mem_toFinset,
      Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _)]
    change (cubicRootsPoly (j p.val.1) (j p.val.2)).eval x=0
    rw [cubicRootsPoly_eval,←he]⟩

theorem geometricTwoTorsionBranch_bijective (p : Pair K) :
    Function.Bijective (geometricTwoTorsionBranch p) := by
  constructor
  · rintro ⟨P,hP⟩ ⟨Q,hQ⟩ he
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h =>
        exact (projectiveInfinity_ne_affine x (congrArg Subtype.val he)).elim
    | some x y h =>
      cases Q with
      | zero => exact (projectiveInfinity_ne_affine x (congrArg Subtype.val he).symm).elim
      | some u v h' =>
        have hx : x=u := projectiveAffine_injective (congrArg Subtype.val he)
        have hy : y=v := by rw [twoTorsion_y_eq ((shortCurve p)⁄L) h hP,
          twoTorsion_y_eq ((shortCurve p)⁄L) h' hQ,hx]
        exact Subtype.ext (Affine.Point.some.injEq .. |>.mpr ⟨hx,hy⟩)
  · intro q
    rcases projectivePoint_eq_infinity_or_affine q.val with h|⟨x,h⟩
    · exact ⟨torsionZero _ _,Subtype.ext h.symm⟩
    · have hx := q.property
      rw [h,geometricCanonicalQuartic,trivialQuartic_mem_affine,Multiset.mem_toFinset,
        Polynomial.mem_roots (cubicRootsPoly_ne_zero _ _)] at hx
      change (cubicRootsPoly (j p.val.1) (j p.val.2)).eval x=0 at hx
      rw [cubicRootsPoly_eval] at hx
      let : ((shortCurve p)⁄L).IsElliptic := by
        change ((shortCurve p).map j).IsElliptic
        infer_instance
      have he : ((shortCurve p)⁄L).toAffine.Equation x 0 := by
        apply (Affine.equation_iff _ _).mpr
        simpa [shortCurve] using hx.symm
      let hn := Affine.equation_iff_nonsingular.mp he
      refine ⟨⟨Affine.Point.some x 0 hn,?_⟩,Subtype.ext h.symm⟩
      rw [two_nsmul,←neg_eq_iff_add_eq_zero,Affine.Point.neg_some,Affine.Point.some.injEq]
      simp [Affine.negY,shortCurve]

theorem geometricTwoTorsionBranch_galois (p : Pair K) (σ : GaloisAut K)
    (P : GeometricTorsion (shortCurve p) 2) :
    (geometricTwoTorsionBranch p
      ⟨galoisPointMap (shortCurve p) σ P.val,by rw [←map_nsmul,P.property,map_zero]⟩).val =
      projectiveLineGaloisMap σ (geometricTwoTorsionBranch p P).val := by
  rcases P with ⟨P,hP⟩
  cases P with
  | zero =>
    exact (projectiveLineGaloisMap_infinity σ).symm
  | some x y h =>
    exact (projectiveLineGaloisMap_affine σ x).symm

def geometricQuarticStabilizerGalois (p : Pair K) (σ : GaloisAut K)
    (s : MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)) :
    MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p) := by
  let g := quarticProjectiveRepresentative s.val.unop
  let f := geometricCanonicalQuartic p
  have hg : f.transform g.val=f := s.property
  have hf : f.map σ.toRingHom=f := by
    simp [f,geometricCanonicalQuartic,trivialQuartic_map,σ.commutes]
  refine ⟨op (ProjGenLinGroup.map σ.toRingHom s.val.unop),?_⟩
  change op (ProjGenLinGroup.map σ.toRingHom s.val.unop) • f=f
  rw [←quarticProjectiveRepresentative_spec s.val.unop,ProjGenLinGroup.map_mk,quarticProjective_smul_mk]
  change f.transform (g.val.map σ.toRingHom)=f
  rw [←hf,←BinaryQuartic.map_transform,hg]

theorem geometricQuarticStabilizerRoot_galois (p : Pair K) (σ : GaloisAut K)
    (s : MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)) :
    (trivialQuarticStabilizerRoot (j p.val.1) (j p.val.2)
      (geometricQuarticStabilizerGalois p σ s)).val =
      projectiveLineGaloisMap σ (trivialQuarticStabilizerRoot (j p.val.1) (j p.val.2) s).val := by
  let g := quarticProjectiveRepresentative s.val.unop
  change projectiveLineGLMap (quarticProjectiveRepresentative
    (ProjGenLinGroup.map σ.toRingHom s.val.unop)) (projectiveInfinity L) =
    projectiveLineGaloisMap σ (projectiveLineGLMap g (projectiveInfinity L))
  rw [projectiveLineGaloisMap_GLMap,projectiveLineGaloisMap_infinity]
  apply projectiveLineGLMap_eq_of_mk
  rw [quarticProjectiveRepresentative_spec,←show ProjGenLinGroup.mk g=s.val.unop from quarticProjectiveRepresentative_spec _,ProjGenLinGroup.map_mk]

def geometricQuarticStabilizerTorsionEquiv (p : Pair K) :
    MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p) ≃
      GeometricTorsion (shortCurve p) 2 :=
  (Equiv.ofBijective _ (trivialQuarticStabilizerRoot_bijective _ _
    (geometricCanonicalQuartic_nonsingular p))).trans
    (Equiv.ofBijective _ (geometricTwoTorsionBranch_bijective p)).symm

/-- The canonical stabilizer/point bijection respects the actual
absolute Galois actions. The local comparison uses `half_diff`
to relate the action to translation on the genus-one curve. -/
theorem geometricQuarticStabilizerTorsion_galois (p : Pair K) (σ : GaloisAut K)
    (s : MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)) :
    (geometricQuarticStabilizerTorsionEquiv p (geometricQuarticStabilizerGalois p σ s)).val =
      galoisPointMap (shortCurve p) σ (geometricQuarticStabilizerTorsionEquiv p s).val := by
  let E := geometricQuarticStabilizerTorsionEquiv p
  have he (t : MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)) :
      geometricTwoTorsionBranch p (E t)=trivialQuarticStabilizerRoot (j p.val.1) (j p.val.2) t := by
    dsimp [E,geometricQuarticStabilizerTorsionEquiv]
    exact Equiv.apply_symm_apply (Equiv.ofBijective _ (geometricTwoTorsionBranch_bijective p)) _
  let P : GeometricTorsion (shortCurve p) 2 :=
    ⟨galoisPointMap (shortCurve p) σ (E s).val,by rw [←map_nsmul,(E s).property,map_zero]⟩
  have h : E (geometricQuarticStabilizerGalois p σ s)=P := by
    apply (geometricTwoTorsionBranch_bijective p).1
    apply Subtype.ext
    rw [he,geometricQuarticStabilizerRoot_galois]
    rw [show (geometricTwoTorsionBranch p P).val=
      projectiveLineGaloisMap σ (geometricTwoTorsionBranch p (E s)).val from
        geometricTwoTorsionBranch_galois p σ (E s),he]
  exact congrArg Subtype.val h

end Geometric


section GroupLaw
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L

theorem geometricQuarticStabilizerTorsion_one (p : Pair K) :
    (geometricQuarticStabilizerTorsionEquiv p 1).val=0 := by
  have he : geometricQuarticStabilizerTorsionEquiv p 1=torsionZero (shortCurve p) 2 := by
    apply (geometricTwoTorsionBranch_bijective p).1
    apply Subtype.ext
    change _=projectiveInfinity L
    exact (congrArg Subtype.val (Equiv.apply_symm_apply
      (Equiv.ofBijective _ (geometricTwoTorsionBranch_bijective p))
      (trivialQuarticStabilizerRoot (j p.val.1) (j p.val.2) 1))).trans
        (trivialQuarticStabilizerRoot_one _ _)
  exact congrArg Subtype.val he

/-- The geometric stabilizer is the two-torsion group, with its
additive law. For the four-element groups the identity-preserving
bijection respects products because the three nonidentity elements
are involutions. -/
theorem geometricQuarticStabilizerTorsion_mul (p : Pair K)
    (s t : MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)) :
    (geometricQuarticStabilizerTorsionEquiv p (s*t)).val=
      (geometricQuarticStabilizerTorsionEquiv p s).val+
        (geometricQuarticStabilizerTorsionEquiv p t).val := by
  let S := MulAction.stabilizer (PGL(Fin 2,L))ᵐᵒᵖ (geometricCanonicalQuartic p)
  let E := geometricQuarticStabilizerTorsionEquiv p
  have h1 : (E 1).val=0 := geometricQuarticStabilizerTorsion_one p
  by_cases hs : s=1
  · rw [hs,one_mul]
    change (E t).val=(E 1).val+(E t).val
    rw [h1,zero_add]
  by_cases ht : t=1
  · rw [ht,mul_one]
    change (E s).val=(E s).val+(E 1).val
    rw [h1,add_zero]
  have hsq (u : S) : u*u=1 := trivialQuarticStabilizer_sq_one _ _
    (geometricCanonicalQuartic_nonsingular p) u
  by_cases hst : s=t
  · rw [hst,hsq t]
    change (E 1).val=(E t).val+(E t).val
    rw [h1,←two_nsmul]
    exact (E t).property.symm
  have hmul1 : s*t≠1 := by
    intro h
    apply hst
    calc
      s=s*(t*t) := by rw [hsq t,mul_one]
      _=(s*t)*t := by group
      _=t := by rw [h,one_mul]
  have hmuls : s*t≠s := fun h=>ht (mul_left_cancel (h.trans (mul_one s).symm))
  have hmult : s*t≠t := fun h=>hs (mul_right_cancel (h.trans (one_mul t).symm))
  obtain ⟨hf,hcard⟩ := trivialQuarticStabilizer_card (j p.val.1) (j p.val.2)
    (geometricCanonicalQuartic_nonsingular p)
  let : Finite S := hf
  let : Fintype S := Fintype.ofFinite _
  have hfour : Fintype.card S=4 := by rw [←Nat.card_eq_fintype_card]; exact hcard
  let U : Finset S := {1,s,t,s*t}
  have hU : U.card=4 := by
    have h₀ : (1:S)∉({s,t,s*t}:Finset S) := by simp [Ne.symm hs,Ne.symm ht,Ne.symm hmul1]
    have h₁ : s∉({t,s*t}:Finset S) := by simp [hst,Ne.symm hmuls]
    have h₂ : t∉({s*t}:Finset S) := by simp [Ne.symm hmult]
    unfold U
    rw [Finset.card_insert_of_notMem h₀,Finset.card_insert_of_notMem h₁,
      Finset.card_insert_of_notMem h₂,Finset.card_singleton]
  have heU : U=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ,hfour,hU])
  let v : GeometricTorsion (shortCurve p) 2 := ⟨(E s).val+(E t).val,by
    rw [nsmul_add,(E s).property,(E t).property,add_zero]⟩
  let u : S := E.symm v
  have hu : (E u).val=(E s).val+(E t).val := congrArg Subtype.val (E.apply_symm_apply v)
  have hs0 : (E s).val≠0 := fun h=>hs (E.injective (Subtype.ext (h.trans h1.symm)))
  have ht0 : (E t).val≠0 := fun h=>ht (E.injective (Subtype.ext (h.trans h1.symm)))
  have hu1 : u≠1 := by
    intro h
    rw [h,h1] at hu
    have hneg : -(E s).val=(E t).val := neg_eq_iff_add_eq_zero.mpr hu.symm
    have hinv : -(E s).val=(E s).val := neg_eq_iff_add_eq_zero.mpr ((two_nsmul _).symm.trans (E s).property)
    exact hst (E.injective (Subtype.ext (hinv.symm.trans hneg)))
  have hus : u≠s := by
    intro h
    rw [h] at hu
    exact ht0 (add_left_cancel (hu.symm.trans (add_zero _).symm))
  have hut : u≠t := by
    intro h
    rw [h] at hu
    exact hs0 (add_right_cancel (hu.symm.trans (zero_add _).symm))
  have hmem : u∈U := heU.symm ▸ Finset.mem_univ u
  have hprod : u=s*t := by
    simpa [U,hu1,hus,hut] using hmem
  change (E (s*t)).val=(E s).val+(E t).val
  rw [←hprod,hu]

end GroupLaw


/-- Rational stabilizer mass for any finite set of admissible tuples
carrying the canonical right stabilizer action. The denominator is
the actual rational two-torsion cardinality. -/
theorem trivialQuarticRational_mass (p : Pair K) (J : Type)
    [Finite J] [MulAction (MulAction.stabilizer (PGL(Fin 2,K))ᵐᵒᵖ
      (trivialQuartic p.val.1 p.val.2)) J] :
    let G := MulAction.stabilizer (PGL(Fin 2,K))ᵐᵒᵖ (trivialQuartic p.val.1 p.val.2)
    letI : Fintype (Quotient (MulAction.orbitRel G J)) := Fintype.ofFinite _
    ∑ q : Quotient (MulAction.orbitRel G J), (1:ℝ)/Nat.card (MulAction.stabilizer G q.out) =
      (Nat.card J:ℝ)/Nat.card {P : (shortCurve p).toAffine.Point // 2 • P=0} := by
  let G := MulAction.stabilizer (PGL(Fin 2,K))ᵐᵒᵖ (trivialQuartic p.val.1 p.val.2)
  let : Finite {P : (shortCurve p).toAffine.Point // 2 • P=0} := twoTorsion_finite (shortCurve p)
  let : Finite G := Finite.of_injective _ (trivialQuarticRationalTorsionEquiv p).injective
  rw [←trivialQuarticRationalStabilizer_card p]
  exact finiteOrbit_stabilizer_mass G J

end SelmerRank
