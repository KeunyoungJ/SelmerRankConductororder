import SelmerRank.QuarticSectionPlace

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open WeierstrassCurve Matrix NumberField NumberField.InfinitePlace MulAction
open scoped Classical MatrixGroups NumberField BigOperators ENNReal

namespace SelmerRank.QuarticPoint

variable {K : Type} [Field K] [NumberField K]
local instance archUniformTupleCharZero (v : InfinitePlace K) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

section Local
variable (v : InfinitePlace K) (W : WeierstrassCurve v.Completion)
    [W.IsShortNF] [W.IsElliptic] (s : ℝ) (hs : 0 < s)

def uniformArchFiber (b : {b : Bool // archLabelAllowed v (archCurveLabel v W) b}) :
    SolubleFiber W := (archCurveGraph_existsUnique v W s hs b.val b.property).choose

theorem uniformArchFiber_graph (b : {b : Bool // archLabelAllowed v (archCurveLabel v W) b}) :
    archCurveGraph v W s b.val (uniformArchFiber v W s hs b).val.val :=
  (archCurveGraph_existsUnique v W s hs b.val b.property).choose_spec.1

theorem uniformArchFiber_bijective : Function.Bijective
    (fun b => Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble)
      (uniformArchFiber v W s hs b)) := by
  have h := archSectionFamily_place v W s hs
  constructor
  · intro b c he
    apply Subtype.ext
    exact (h.unique (Quotient.mk _ (uniformArchFiber v W s hs c))).unique
      ⟨_,he,uniformArchFiber_graph v W s hs b⟩ ⟨_,rfl,uniformArchFiber_graph v W s hs c⟩
  · intro q
    obtain ⟨b,⟨f,hf,hg⟩,_⟩ := h.unique q
    let c : {b : Bool // archLabelAllowed v (archCurveLabel v W) b} :=
      ⟨b,(h.range b).mpr ⟨f,hg⟩⟩
    have hc : uniformArchFiber v W s hs c = f :=
      (archCurveGraph_existsUnique v W s hs b c.property).unique
        (uniformArchFiber_graph v W s hs c) hg
    exact ⟨c,by dsimp only; rw [hc]; exact hf⟩

def uniformArchFiberEquiv :
    {b : Bool // archLabelAllowed v (archCurveLabel v W) b} ≃ SolubleOrbit W :=
  Equiv.ofBijective _ (uniformArchFiber_bijective v W s hs)

end Local

/-- A finite index set depending only on the sign vector and the signature. -/
abbrev ArchSectionIndex (σ : ArchSectionLabels K) :=
  ∀ v, {b : Bool // archLabelAllowed v (σ v) b}

def archSignStabilizer (σ : ArchSectionLabels K) : ℕ :=
  ∏ v, if σ v then 4 else 2

def archProjectedWeight (σ b : ArchSectionLabels K) (A B : ArchSectionCoordinates K)
    (s : ℝ) (f : QuarticArchComplexCoefficients K) : ℝ≥0∞ :=
  if archSectionWindow σ b A B s f then (archSignStabilizer σ : ℝ≥0∞)⁻¹ else 0

variable (W : ∀ v : InfinitePlace K, WeierstrassCurve v.Completion)
    [∀ v, (W v).IsShortNF] [∀ v, (W v).IsElliptic]

def archSignVector : ArchSectionLabels K := fun v => archCurveLabel v (W v)
def archCoordinatesA : ArchSectionCoordinates K := fun v => Completion.extensionEmbedding v (W v).a₄
def archCoordinatesB : ArchSectionCoordinates K := fun v => Completion.extensionEmbedding v (W v).a₆

variable (s : ℝ) (hs : 0 < s)

def uniformArchEquiv : ArchSectionIndex (archSignVector W) ≃ ArchOrbit W :=
  Equiv.piCongrRight (fun v => uniformArchFiberEquiv v (W v) s hs)

def uniformArchTuple (b : ArchSectionIndex (archSignVector W)) : QuarticArchSpace K :=
  fun v => (uniformArchFiber v (W v) s hs (b v)).val.val

theorem uniformArchTuple_graph (b : ArchSectionIndex (archSignVector W)) :
    archTupleGraph (archSignVector W) (fun v => (b v).val) (archCoordinatesA W) (archCoordinatesB W) s
      (quarticArchComplexCoefficients (uniformArchTuple W s hs b)) :=
  fun v => ⟨rfl,uniformArchFiber_graph v (W v) s hs (b v)⟩

theorem uniformArchTuple_nonsingular (b : ArchSectionIndex (archSignVector W)) (v : InfinitePlace K) :
    (uniformArchTuple W s hs b v).nonsingular :=
  (uniformArchFiber v (W v) s hs (b v)).val.property.2.2

theorem uniformArchTuple_bound (C : ℝ) (ha : ∀ v, ‖(W v).a₄‖ ≤ C*s^2)
    (hb : ∀ v, ‖(W v).a₆‖ ≤ C*s^3) (b : ArchSectionIndex (archSignVector W))
    (v : InfinitePlace K) (i : Fin 5) :
    ‖(uniformArchTuple W s hs b v).coeffs i‖ ≤ s*(6*(1+2*C)) :=
  (archSectionFamily_place v (W v) s hs).bound _ _ (uniformArchFiber_graph v (W v) s hs (b v))
    C (ha v) (hb v) i

theorem uniformArchTuple_complete (f : ∀ v, SolubleFiber (W v)) :
    ∃! b : ArchSectionIndex (archSignVector W), ∃ g : QuarticArchGroup K,
      g • uniformArchTuple W s hs b = (fun v => (f v).val.val : QuarticArchSpace K) := by
  let o : ArchOrbit W := fun v => Quotient.mk _ (f v)
  let e := uniformArchEquiv W s hs
  let b := e.symm o
  have he (v : InfinitePlace K) : ∃ g : GL (Fin 2) v.Completion,
      (uniformArchTuple W s hs b v).transform g.val = (f v).val.val :=
    Quotient.exact (show Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble)
      (uniformArchFiber v (W v) s hs (b v)) = Quotient.mk _ (f v) from
        congrFun (e.apply_symm_apply o) v)
  choose g hg using he
  refine ⟨b,⟨fun v => MulOpposite.op (ProjGenLinGroup.mk (g v)),?_⟩,?_⟩
  · exact funext fun v => (quarticProjective_smul_mk _ (g v)).trans (hg v)
  · rintro c ⟨h,hh⟩
    apply e.injective
    refine Eq.trans ?_ (e.apply_symm_apply o).symm
    funext v
    exact Quotient.sound ⟨quarticProjectiveRepresentative (h v).unop,congrFun hh v⟩

theorem uniformArchTuple_stabilizer (b : ArchSectionIndex (archSignVector W)) :
    Nat.card (stabilizer (QuarticArchGroup K) (uniformArchTuple W s hs b)) =
      archSignStabilizer (archSignVector W) := by
  rw [Nat.card_congr (archStabilizerEquiv _),Nat.card_pi,archSignStabilizer]
  exact Finset.prod_congr rfl fun v _ =>
    archCurveLabel_stabilizer v (W v) (uniformArchFiber v (W v) s hs (b v))

/-- The weight at arbitrary g is determined by a finite sign label and the projection
of the polynomial graph evaluated at g⁻¹ • f. -/
theorem uniformArchTuple_weight (b : ArchSectionIndex (archSignVector W))
    (f : QuarticArchSpace K) (g : QuarticArchGroup K) :
    quarticArchWindowWeight (uniformArchTuple W s hs b) f g (quarticArchSmallWindow K) =
      archProjectedWeight (archSignVector W) (fun v => (b v).val)
        (archCoordinatesA W) (archCoordinatesB W) s (quarticArchComplexCoefficients (g⁻¹ • f)) := by
  rw [quarticArchSmallWindow_weight _ _ (uniformArchTuple_nonsingular W s hs b),
    uniformArchTuple_stabilizer,archProjectedWeight]
  have he := archSectionWindow_iff (uniformArchTuple_graph W s hs b) (g⁻¹ • f)
  by_cases h : g⁻¹ • f ∈ quarticArchSmallWindowOrbit (uniformArchTuple W s hs b)
  · rw [ite_eq_left (he.mpr h),Set.indicator_of_mem h,mul_one]
  · rw [ite_eq_right (mt he.mp h),Set.indicator_of_notMem h,mul_zero]

theorem uniformArchTuple_mass :
    (∑' b : ArchSectionIndex (archSignVector W),
      (Nat.card (stabilizer (QuarticArchGroup K) (uniformArchTuple W s hs b)):ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (1/2^(Module.finrank ℚ K)) := by
  let e := uniformArchEquiv W s hs
  let r (v : InfinitePlace K) (q : SolubleOrbit (W v)) :=
    uniformArchFiber v (W v) s hs ((uniformArchFiberEquiv v (W v) s hs).symm q)
  rw [←solubleOrbit_mass_arch_ennreal W r]
  exact (e.symm.tsum_eq (fun b =>
    (Nat.card (stabilizer (QuarticArchGroup K) (uniformArchTuple W s hs b)):ℝ≥0∞)⁻¹)).symm

end SelmerRank.QuarticPoint
