import SelmerRank.GaloisPoints

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical

namespace SelmerRank

variable {K : Type} [Field K] (W : WeierstrassCurve K)

/-- Continuous cocycles of the absolute Galois group with values in E[m].
The topology on the target is discrete, encoded by local constancy. -/
structure TorsionCocycle (m : ℕ) where
  val : GaloisAut K → GeometricPoints W
  locallyConstant : IsLocallyConstant val
  torsion : ∀ σ, m • val σ = 0
  cocycle : ∀ σ τ, val (σ*τ) = val σ + galoisPointMap W σ (val τ)

/-- The coboundary of a geometric point. -/
def coboundary (Q : GeometricPoints W) (σ : GaloisAut K) : GeometricPoints W :=
  galoisPointMap W σ Q - Q

theorem coboundary_add (P Q : GeometricPoints W) (σ : GaloisAut K) :
    coboundary W (P+Q) σ = coboundary W P σ + coboundary W Q σ := by
  simp only [coboundary,map_add]
  abel

theorem coboundary_sub (P Q : GeometricPoints W) (σ : GaloisAut K) :
    coboundary W (P-Q) σ = coboundary W P σ - coboundary W Q σ := by
  simp only [coboundary,map_sub]
  abel

/-- Cohomology identifies two cocycles when their difference is the coboundary
of a point killed by m. -/
def torsionCocycleSetoid (m : ℕ) : Setoid (TorsionCocycle W m) where
  r a b := ∃ Q : GeometricPoints W, m • Q = 0 ∧
    ∀ σ, a.val σ = b.val σ + coboundary W Q σ
  iseqv := by
    constructor
    · intro a
      exact ⟨0,by simp,fun σ => by simp [coboundary]⟩
    · rintro a b ⟨Q,hQ,hab⟩
      refine ⟨-Q,by simp [hQ],fun σ => ?_⟩
      rw [hab σ]
      simp only [coboundary,map_neg]
      abel
    · rintro a b c ⟨P,hP,h1⟩ ⟨Q,hQ,h2⟩
      refine ⟨P+Q,by simp [nsmul_add,hP,hQ],fun σ => ?_⟩
      rw [h1 σ,h2 σ,coboundary_add]
      abel

/-- The continuous first Galois cohomology set H¹(K,E[m]). -/
abbrev TorsionH1 (m : ℕ) := Quotient (torsionCocycleSetoid W m)

/-- Multiplication by m is surjective onto the rational points in the
geometric point group. This is the division-point input to Kummer theory;
it follows from surjectivity of multiplication on geometric points. -/
def DivisionPointInput (m : ℕ) : Prop :=
  ∀ P : W.toAffine.Point, ∃ Q : GeometricPoints W, m • Q = rationalPointMap W P

def divisionPoint {m : ℕ} (h : DivisionPointInput W m) (P : W.toAffine.Point) :
    GeometricPoints W := (h P).choose

theorem divisionPoint_spec {m : ℕ} (h : DivisionPointInput W m) (P : W.toAffine.Point) :
    m • divisionPoint W h P = rationalPointMap W P := (h P).choose_spec

/-- The continuous torsion cocycle of an m-division point of a rational point. -/
def kummerCocycle {m : ℕ} (P : W.toAffine.Point) (Q : GeometricPoints W)
    (hQ : m • Q = rationalPointMap W P) : TorsionCocycle W m where
  val := coboundary W Q
  locallyConstant := (galoisPointMap_locallyConstant W Q).comp (· - Q)
  torsion := by
    intro σ
    rw [coboundary,nsmul_sub,← map_nsmul,hQ,galoisPointMap_rational,sub_self]
  cocycle := by
    intro σ τ
    simp only [coboundary,galoisPointMap_mul,map_sub]
    abel

def kummerClass {m : ℕ} (h : DivisionPointInput W m) (P : W.toAffine.Point) :
    TorsionH1 W m :=
  Quotient.mk _ (kummerCocycle W P (divisionPoint W h P) (divisionPoint_spec W h P))

/-- Independence of the chosen division point. -/
theorem kummerClass_eq_of_lift {m : ℕ} (h : DivisionPointInput W m)
    (P : W.toAffine.Point) (Q : GeometricPoints W) (hQ : m • Q = rationalPointMap W P) :
    kummerClass W h P = Quotient.mk (torsionCocycleSetoid W m) (kummerCocycle W P Q hQ) := by
  apply Quotient.sound
  refine ⟨divisionPoint W h P-Q,?_,?_⟩
  · rw [nsmul_sub,divisionPoint_spec,hQ,sub_self]
  · intro σ
    change coboundary W (divisionPoint W h P) σ = coboundary W Q σ +
      coboundary W (divisionPoint W h P-Q) σ
    rw [coboundary_sub]
    abel

/-- If rational points differ by an m-multiple, their Kummer classes agree. -/
theorem kummerClass_eq_of_sub_mem {m : ℕ} (h : DivisionPointInput W m)
    (P R : W.toAffine.Point) (hPR : P-R ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range) :
    kummerClass W h P = kummerClass W h R := by
  obtain ⟨Z,hZ⟩ := hPR
  change m • Z = P-R at hZ
  apply Quotient.sound
  let Q := divisionPoint W h P - divisionPoint W h R - rationalPointMap W Z
  refine ⟨Q,?_,?_⟩
  · dsimp [Q]
    rw [nsmul_sub,nsmul_sub,divisionPoint_spec,divisionPoint_spec,← map_nsmul,hZ,map_sub,sub_self]
  · intro σ
    change coboundary W (divisionPoint W h P) σ =
      coboundary W (divisionPoint W h R) σ + coboundary W Q σ
    dsimp [Q]
    rw [coboundary_sub,coboundary_sub]
    simp only [coboundary,galoisPointMap_rational,sub_self,sub_zero]
    abel

/-- Conversely equality of Kummer classes descends an m-division point to K. -/
theorem sub_mem_of_kummerClass_eq [CharZero K] {m : ℕ} (h : DivisionPointInput W m)
    (P R : W.toAffine.Point) (he : kummerClass W h P = kummerClass W h R) :
    P-R ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range := by
  obtain ⟨Q,hQ,hc⟩ := Quotient.exact he
  let Z := divisionPoint W h P - divisionPoint W h R - Q
  have hfix : ∀ σ, galoisPointMap W σ Z = Z := by
    intro σ
    have hh := hc σ
    change coboundary W (divisionPoint W h P) σ =
      coboundary W (divisionPoint W h R) σ + coboundary W Q σ at hh
    apply sub_eq_zero.mp
    change coboundary W Z σ = 0
    dsimp [Z]
    rw [coboundary_sub,coboundary_sub,hh]
    abel
  obtain ⟨Z₀,hZ₀⟩ := (rationalPointMap_range_iff_fixed W Z).mpr hfix
  refine ⟨Z₀,?_⟩
  apply rationalPointMap_injective W
  change rationalPointMap W (m • Z₀) = rationalPointMap W (P-R)
  rw [map_nsmul,hZ₀,map_sub]
  dsimp [Z]
  rw [nsmul_sub,nsmul_sub,divisionPoint_spec,divisionPoint_spec,hQ,sub_zero]

def kummerQuotient {m : ℕ} (h : DivisionPointInput W m) :
    DivisionQuotient W.toAffine.Point m → TorsionH1 W m :=
  Quotient.lift (kummerClass W h) fun P R hPR =>
    kummerClass_eq_of_sub_mem W h P R ((QuotientAddGroup.eq_iff_sub_mem).mp (Quotient.sound hPR))

theorem kummerQuotient_injective [CharZero K] {m : ℕ} (h : DivisionPointInput W m) :
    Function.Injective (kummerQuotient W h) := by
  intro P R
  induction P using QuotientAddGroup.induction_on with
  | _ P =>
    induction R using QuotientAddGroup.induction_on with
    | _ R =>
      intro he
      exact QuotientAddGroup.eq_iff_sub_mem.mpr (sub_mem_of_kummerClass_eq W h P R he)

end SelmerRank
