import SelmerRank.QuarticArchResidueDiscrepancy
import SelmerRank.QuarticSectionLattice

/-!
F. Barroero and M. Widmer, Counting Lattice Points and O-Minimal Structures,
IMRN 2014, no. 18, 4932–4957, Theorem 1.3, https://doi.org/10.1093/imrn/rnt102.
The accepted revision of 27 April 2013 has Definition 1.2(4) on p. 3,
the real exponential example on p. 4 and Theorem 1.3 on p. 5.
https://www.ma.rhul.ac.uk/mwidmer/Publications/Omincount_final.pdf#page=5

BarroeroWidmerProjectionInput is the explicit published input here.
The projection forgets finitely many real coordinates. Its boundedness
hypothesis is on the projected fibers. The witness itself need not be bounded.
All arithmetic residues, scales, translations and group matrices vary in
fixed parameter spaces. The empty projection contributes one.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField BigOperators

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]

/-- Direct application to the translated family in product coordinates. -/
theorem quarticWindowFamily_BW (hBW : BarroeroWidmerProjectionInput)
    (σ b : ArchSectionLabels K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ArchQuarticParams K)
      (L : Submodule ℤ (ArchQuarticIndex K → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
      latticeDiscrepancy L {x | quarticWindowFamily σ b (t,x)} ≤
        C * projectedLatticeError L {x | quarticWindowFamily σ b (t,x)} := by
  have h : 0 < Fintype.card (ArchQuarticIndex K) := by
    rw [archQuarticIndex_card]
    exact Nat.mul_pos (by decide) Module.finrank_pos
  let _ := Fintype.card_pos_iff.mp h
  have hb (t : ArchQuarticParams K) := quarticWindowFamily_bounded σ b t
  simp_rw [quarticWindowFamily_iff] at hb ⊢
  exact hBW (ArchQuarticIndex K) (ArchQuarticParams K) (ArchCutWitness K)
    (quarticWindowFamilyGraph σ b) (quarticWindowFamilyGraph_definable σ b) hb

theorem archSectionWindow_iff_actual (σ b : ArchSectionLabels K)
    (p : ArchPair K) (hp : archRegular p) (s : ℝ) (hs : 0 < s)
    (g : QuarticArchGroup K) (f : QuarticArchSpace K) :
    archSectionWindow σ b (archMixedCoordinates p.1) (archMixedCoordinates p.2) s
      (quarticArchComplexCoefficients (g⁻¹ • f)) ↔ archActualWindow σ b p hp s hs g f := by
  let : ∀ v, (archPairCurve p v).IsElliptic := archPairCurve_elliptic p (fun v => (hp v).2.2)
  rw [←archCoordinatesA_pair p,←archCoordinatesB_pair p]
  constructor
  · rintro ⟨w,hw,hx⟩
    let c : ArchSectionIndex (archSignVector (archPairCurve p)) :=
      fun v => ⟨b v,archPlaceGraph_allowed _ _ _ _ _ _ (hw v).2⟩
    have hσ : archSignVector (archPairCurve p) = σ := funext fun v => (hw v).1
    refine ⟨c,hσ,rfl,(archSectionWindow_iff (uniformArchTuple_graph (archPairCurve p) s hs c) _).mp ?_⟩
    rw [←hσ] at hw
    exact ⟨w,hw,hx⟩
  · rintro ⟨c,rfl,rfl,hc⟩
    exact (archSectionWindow_iff (uniformArchTuple_graph (archPairCurve p) s hs c) _).mpr hc

abbrev QuarticShellParams (K P : Type) [Field K] :=
  (ℝ × ℝ) × ℝ × ArchSectionMatrix K × P

abbrev QuarticShellWitness (K D : Type) [Field K] [NumberField K] := ArchCutWitness K × D

/-- The invariant slice has the correct content normalization and uses
the half-open convention Z ≤ H₀ < 2Z. The auxiliary family Ω can have its
own fixed finite-dimensional witnesses. -/
def quarticShellSlice (a : IntegralContent K) (Z : ℝ) (p : ArchPair K) : Prop :=
  archDomain p ∧ (excessNorm a)^12*Z ≤ archPairHeight p ∧
    archPairHeight p < (excessNorm a)^12*(2*Z)

theorem quarticShellSlice_iff (a : IntegralContent K) (Z : ℝ) (p : ArchPair K) :
    quarticShellSlice a Z p ↔ archDomain p ∧ Z ≤ archPairHeight p/(excessNorm a)^12 ∧
      archPairHeight p/(excessNorm a)^12 < 2*Z := by
  have h := pow_pos (zero_lt_one.trans_le (excessNorm_one_le a)) 12
  rw [quarticShellSlice,le_div_iff₀ h,div_lt_iff₀ h,mul_comm Z,mul_comm (2*Z)]

variable {P D : Type}

/-- Mixed-space points in one sign and section label, before imposing residues. -/
def quarticShellWindow (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K)
    (t : P) : Set (ArchQuarticMixed K) :=
  {y | ∃ (p : ArchPair K) (hp : quarticShellSlice a Z p), (∃ d, Ω ((t,p),d)) ∧
    archActualWindow σ b p hp.1.1 (archQuarticScale K Z) (archQuarticScale_pos K hZ)
      g (archQuarticOfMixed y)}

def quarticShellWindowGraph (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
    (z : (QuarticShellParams K P × ArchQuarticMixed K) × QuarticShellWitness K D) : Prop :=
  let u := z.1.1
  let p := z.2.1.1
  archDomain p ∧ u.1.1 ≤ archPairHeight p ∧ archPairHeight p < u.1.2 ∧
    Ω ((u.2.2.2,p),z.2.2) ∧
    archSectionWindowGraph σ b (archMixedCoordinates p.1) (archMixedCoordinates p.2)
      u.2.1 (archMatrixAction u.2.2.1 (archQuarticMixedCoeffs z.1.2)) z.2.1.2

def quarticShellParams (a : IntegralContent K) (Z : ℝ) (g : QuarticArchGroup K) (t : P) :
    QuarticShellParams K P :=
  (((excessNorm a)^12*Z,(excessNorm a)^12*(2*Z)),archQuarticScale K Z,archActionMatrix g⁻¹,t)

theorem quarticShellWindow_eq (Ω : (P × ArchPair K) × D → Prop) (σ b : ArchSectionLabels K)
    (a : IntegralContent K) (Z : ℝ) (hZ : 0 < Z) (g : QuarticArchGroup K) (t : P) :
    quarticShellWindow Ω σ b a Z hZ g t =
      {y | ∃ w, quarticShellWindowGraph Ω σ b ((quarticShellParams a Z g t,y),w)} := by
  ext y
  simp only [quarticShellWindow,Set.mem_ofPred_eq,quarticShellWindowGraph,quarticShellParams,
    ←archQuarticOfMixed_coeffs,archMatrixAction_apply]
  constructor
  · rintro ⟨p,hp,⟨d,hd⟩,hx⟩
    obtain ⟨w,hw⟩ := (archSectionWindow_iff_actual σ b p hp.1.1 _ _ g _).mpr hx
    exact ⟨((p,w),d),hp.1,hp.2.1,hp.2.2,hd,hw⟩
  · rintro ⟨⟨⟨p,w⟩,d⟩,hp,hl,hu,hd,hw⟩
    exact ⟨p,⟨hp,hl,hu⟩,⟨d,hd⟩,
      (archSectionWindow_iff_actual σ b p hp.1 _ _ g _).mp ⟨w,hw⟩⟩

variable [AddCommGroup P] [Module ℝ P] [AddCommGroup D] [Module ℝ D]

theorem quarticShellWindowGraph_definable {Ω : (P × ArchPair K) × D → Prop}
    (hΩ : RealExpRegion _ Ω) (σ b : ArchSectionLabels K) :
    RealExpRegion _ (quarticShellWindowGraph Ω σ b) := by
  let E := (QuarticShellParams K P × ArchQuarticMixed K) × QuarticShellWitness K D
  let l := LinearMap.fst ℝ (QuarticShellParams K P × ArchQuarticMixed K) (QuarticShellWitness K D)
  let k := LinearMap.snd ℝ (QuarticShellParams K P × ArchQuarticMixed K) (QuarticShellWitness K D)
  let u := (LinearMap.fst ℝ (QuarticShellParams K P) (ArchQuarticMixed K)).comp l
  let y := (LinearMap.snd ℝ (QuarticShellParams K P) (ArchQuarticMixed K)).comp l
  let bounds := (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ArchSectionMatrix K × P)).comp u
  let sm := (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ArchSectionMatrix K × P)).comp u
  let s := (LinearMap.fst ℝ ℝ (ArchSectionMatrix K × P)).comp sm
  let mt := (LinearMap.snd ℝ ℝ (ArchSectionMatrix K × P)).comp sm
  let m := (LinearMap.fst ℝ (ArchSectionMatrix K) P).comp mt
  let t := (LinearMap.snd ℝ (ArchSectionMatrix K) P).comp mt
  let pw := (LinearMap.fst ℝ (ArchCutWitness K) D).comp k
  let d := (LinearMap.snd ℝ (ArchCutWitness K) D).comp k
  let p := (LinearMap.fst ℝ (ArchPair K) (ArchSectionWitness K)).comp pw
  let w := (LinearMap.snd ℝ (ArchPair K) (ArchSectionWitness K)).comp pw
  let A := (LinearMap.fst ℝ (mixedSpace K) (mixedSpace K)).comp p
  let B := (LinearMap.snd ℝ (mixedSpace K) (mixedSpace K)).comp p
  let r := (LinearMap.fst ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp w
  let x := (LinearMap.snd ℝ (QuarticArchComplexCoefficients K) (QuarticArchComplexParameters K)).comp w
  let pr (n : ℕ) (v : InfinitePlace K) (i : Fin n) :
      (InfinitePlace K → Fin n → ℂ) →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i).comp
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Fin n → ℂ) v)
  let pm (v : InfinitePlace K) (i j : Fin 5) : ArchSectionMatrix K →ₗ[ℝ] ℂ :=
    (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5 => ℂ) j).comp
      ((LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5 => Fin 5 → ℂ) i).comp
        (LinearMap.proj (R:=ℝ) (φ:=fun _ : InfinitePlace K => Fin 5 → Fin 5 → ℂ) v))
  let co (i : Fin 5) := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5 => mixedSpace K) i).comp y
  have hM : ∀ v i j, RealExpComplex E (fun z => m z v i j) :=
    fun v i j => RealExpComplex.linear ((pm v i j).comp m)
  have hf : ∀ v i, RealExpComplex E (fun z => archQuarticMixedCoeffs (y z) v i) :=
    fun v i => RealExpComplex.linear ((archMixedLinear v).comp (co i))
  refine (archDomain_definable.comp p).and
    ((RealExpRegion.le (.linear ((LinearMap.fst ℝ ℝ ℝ).comp bounds)) (archHeight_definable.comp p)).and
     ((RealExpRegion.lt (archHeight_definable.comp p) (.linear ((LinearMap.snd ℝ ℝ ℝ).comp bounds))).and
      ((hΩ.comp ((t.prod p).prod d)).and ?_)))
  exact archSectionWindowGraph_definable σ b (archMixedCoordinates ∘ A) (archMixedCoordinates ∘ B)
    s (fun z => archMatrixAction (m z) (archQuarticMixedCoeffs (y z))) w
    (fun v => RealExpComplex.linear ((archMixedLinear v).comp A))
    (fun v => RealExpComplex.linear ((archMixedLinear v).comp B)) (.linear s)
    (archMatrixAction_definable m (archQuarticMixedCoeffs ∘ y) hM hf)
    (fun v i => RealExpComplex.linear ((pr 5 v i).comp r))
    (fun v i => RealExpComplex.linear ((pr 3 v i).comp x))

end SelmerRank.QuarticPoint
