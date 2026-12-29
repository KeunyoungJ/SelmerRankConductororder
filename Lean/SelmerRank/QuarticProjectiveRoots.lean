import SelmerRank.ProjectiveLineCoordinates
import SelmerRank.QuarticCriticalPolynomial
import SelmerRank.QuarticRootNormalization
import SelmerRank.ShortDivisionDegrees

set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open scoped Classical MatrixGroups

namespace SelmerRank
variable {F : Type} [Field F]

def BinaryQuartic.projectiveRoots (f : BinaryQuartic F) : Set (ProjectiveLinePoint F) :=
  projectiveImage {v | f.eval (v 0) (v 1)=0}

theorem BinaryQuartic.eval_smul (f : BinaryQuartic F) (t x y : F) :
    f.eval (t*x) (t*y)=t^4*f.eval x y := by
  unfold BinaryQuartic.eval
  ring

theorem BinaryQuartic.mem_projectiveRoots_mk (f : BinaryQuartic F) (v : Fin 2→F) (hv : v≠0) :
    Projectivization.mk F v hv∈f.projectiveRoots ↔ f.eval (v 0) (v 1)=0 := by
  constructor
  · rintro ⟨w,hw,hr,he⟩
    obtain ⟨t,ht⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp he.symm
    change f.eval (w 0) (w 1)=0 at hr
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    change (t:F)*w 0=v 0 at h0
    change (t:F)*w 1=v 1 at h1
    rw [← h0,← h1,f.eval_smul,hr,mul_zero]
  · exact fun h=>⟨v,hv,h,rfl⟩

theorem BinaryQuartic.mem_projectiveRoots_infinity (f : BinaryQuartic F) :
    projectiveInfinity F∈f.projectiveRoots ↔ f.a₀=0 := by
  rw [projectiveInfinity,BinaryQuartic.mem_projectiveRoots_mk]
  simp [BinaryQuartic.eval]

theorem BinaryQuartic.mem_projectiveRoots_affine (f : BinaryQuartic F) (x : F) :
    projectiveAffine x∈f.projectiveRoots ↔ f.eval x 1=0 := by
  rw [projectiveAffine,BinaryQuartic.mem_projectiveRoots_mk]
  rfl

theorem BinaryQuartic.mem_projectiveRoots_transform (f : BinaryQuartic F)
    (g : GL (Fin 2) F) (p : ProjectiveLinePoint F) :
    p∈(f.transform g.val).projectiveRoots ↔ projectiveLineGLMap g p∈f.projectiveRoots := by
  rw [← p.mk_rep,projectiveLineGLMap_mk,BinaryQuartic.mem_projectiveRoots_mk,
    BinaryQuartic.mem_projectiveRoots_mk,BinaryQuartic.transform_eval]
  simp only [Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  exact ⟨fun h=>(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero g.det_ne_zero)),fun h=>by rw [h,mul_zero]⟩

def BinaryQuartic.projectiveRootsEquiv (f : BinaryQuartic F) (g : GL (Fin 2) F) :
    (f.transform g.val).projectiveRoots ≃ f.projectiveRoots :=
  (projectiveLineGLEquiv g).subtypeEquiv (fun p=>f.mem_projectiveRoots_transform g p)

theorem BinaryQuartic.affinePolynomial_eval (f : BinaryQuartic F) (x : F) :
    f.affinePolynomial.eval x=f.eval x 1 := by
  simp [BinaryQuartic.affinePolynomial,BinaryQuartic.eval]

theorem BinaryQuartic.exists_projective_root [IsAlgClosed F] (f : BinaryQuartic F) :
    ∃ x y : F, (x≠0 ∨ y≠0) ∧ f.eval x y=0 := by
  by_cases ha : f.a₀=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [BinaryQuartic.eval,ha]⟩
  · have hc : f.affinePolynomial.coeff 4=f.a₀ := by
      simp [BinaryQuartic.affinePolynomial,coeff_add,coeff_C_mul,coeff_X_pow]
    have hd : f.affinePolynomial.degree≠0 := by
      have h := le_natDegree_of_ne_zero (hc ▸ ha)
      intro he
      rw [natDegree,he] at h
      simp at h
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f.affinePolynomial hd
    exact ⟨x,1,Or.inr one_ne_zero,(f.affinePolynomial_eval x).symm.trans hx⟩

variable [CharZero F] [IsAlgClosed F]

theorem BinaryQuartic.exists_geometric_normalization (f : BinaryQuartic F) (hf : f.nonsingular) :
    ∃ g : GL (Fin 2) F, f.transform g.val=trivialQuartic f.normalizedA f.normalizedB := by
  obtain ⟨x,y,hxy,hroot⟩ := f.exists_projective_root
  obtain ⟨g,hg,h⟩ := f.rational_root_trivial hf x y hxy hroot
  exact ⟨GeneralLinearGroup.mkOfDetNeZero g hg,h⟩

def cubicRootsPoly (A B : F) : F[X] := X^3+C A*X+C B

omit [IsAlgClosed F] in
theorem cubicRootsPoly_degree (A B : F) : (cubicRootsPoly A B).natDegree=3 := by
  unfold cubicRootsPoly
  compute_degree!

omit [IsAlgClosed F] in
theorem cubicRootsPoly_ne_zero (A B : F) : cubicRootsPoly A B≠0 :=
  ne_zero_of_natDegree_gt (n:=0) (by rw [cubicRootsPoly_degree]; decide)

omit [CharZero F] [IsAlgClosed F] in
theorem cubicRootsPoly_eval (A B x : F) : (cubicRootsPoly A B).eval x=x^3+A*x+B := by
  simp [cubicRootsPoly]

theorem cubicRootsPoly_card (A B : F) (h : (trivialQuartic A B).nonsingular) :
    (cubicRootsPoly A B).roots.toFinset.card=3 := by
  rw [polynomial_distinct_roots_card _ (cubicRootsPoly_ne_zero A B),cubicRootsPoly_degree]
  intro x hx hdx
  rw [cubicRootsPoly_eval] at hx
  have he : (cubicRootsPoly A B).derivative.eval x=3*x^2+A := by
    simp [cubicRootsPoly,Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_pow]
  rw [he] at hdx
  have hA : A= -3*x^2 := by linear_combination hdx
  have hB : B=2*x^3 := by rw [hA] at hx; linear_combination hx
  apply h
  change 4*(trivialQuartic A B).I^3-(trivialQuartic A B).J^2=0
  rw [(trivialQuartic_invariants A B).1,(trivialQuartic_invariants A B).2,hA,hB]
  ring

omit [IsAlgClosed F] in
theorem trivialQuartic_mem_affine (A B x : F) :
    projectiveAffine x∈(trivialQuartic A B).projectiveRoots ↔ x∈(cubicRootsPoly A B).roots.toFinset := by
  rw [BinaryQuartic.mem_projectiveRoots_affine,Multiset.mem_toFinset,
    Polynomial.mem_roots (cubicRootsPoly_ne_zero A B)]
  change (trivialQuartic A B).eval x 1=0 ↔ (cubicRootsPoly A B).eval x=0
  rw [cubicRootsPoly_eval]
  have he : (trivialQuartic A B).eval x 1=4*(x^3+A*x+B) := by
    simp [trivialQuartic,BinaryQuartic.eval]
    ring
  rw [he,mul_eq_zero]
  simp

def trivialQuarticRootsEquiv (A B : F) :
    Option {x : F // x∈(cubicRootsPoly A B).roots.toFinset} ≃
      (trivialQuartic A B).projectiveRoots :=
  Equiv.ofBijective
    (fun p=>match p with
      | none=>⟨projectiveInfinity F,(BinaryQuartic.mem_projectiveRoots_infinity _).mpr rfl⟩
      | some x=>⟨projectiveAffine x.val,(trivialQuartic_mem_affine A B x.val).mpr x.property⟩)
    ⟨by
      intro p q h
      have he := congrArg Subtype.val h
      cases p <;> cases q
      · rfl
      · exact (projectiveInfinity_ne_affine _ he).elim
      · exact (projectiveInfinity_ne_affine _ he.symm).elim
      · exact congrArg some (Subtype.ext (projectiveAffine_injective he)),
      by
        intro p
        rcases projectivePoint_eq_infinity_or_affine p.val with h|⟨x,h⟩
        · exact ⟨none,Subtype.ext h.symm⟩
        · have hr := p.property
          rw [h] at hr
          exact ⟨some ⟨x,(trivialQuartic_mem_affine A B x).mp hr⟩,Subtype.ext h.symm⟩⟩

theorem trivialQuarticRoots_card (A B : F) (h : (trivialQuartic A B).nonsingular) :
    Finite (trivialQuartic A B).projectiveRoots ∧ Nat.card (trivialQuartic A B).projectiveRoots=4 := by
  let e := trivialQuarticRootsEquiv A B
  refine ⟨Finite.of_equiv _ e,?_⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe,
    cubicRootsPoly_card A B h]

theorem BinaryQuartic.projectiveRoots_card (f : BinaryQuartic F) (hf : f.nonsingular) :
    Finite f.projectiveRoots ∧ Nat.card f.projectiveRoots=4 := by
  obtain ⟨g,hg⟩ := f.exists_geometric_normalization hf
  have hn := (f.normalized_transform g.val g.det_ne_zero).2.2.mpr hf
  rw [hg] at hn
  obtain ⟨hfin,hc⟩ := trivialQuarticRoots_card _ _ hn
  have e := f.projectiveRootsEquiv g
  rw [hg] at e
  let := hfin
  exact ⟨Finite.of_equiv _ e,(Nat.card_congr e.symm).trans hc⟩

end SelmerRank
