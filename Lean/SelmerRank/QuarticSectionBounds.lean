import SelmerRank.QuarticSectionCut
import SelmerRank.ArchLatticeFamily

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open WeierstrassCurve NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical NumberField

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K]

def archQuarticScale (K : Type) [Field K] [NumberField K] (Z : ℝ) : ℝ :=
  Z^(1/(6*(Module.finrank ℚ K : ℝ)))

theorem archQuarticScale_pos (K : Type) [Field K] [NumberField K] {Z : ℝ} (hZ : 0 < Z) :
    0 < archQuarticScale K Z := Real.rpow_pos_of_pos hZ _

theorem archQuarticScale_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Z T : ℝ), 0 < Z → ∀ p ∈ archConductorCut (K:=K) Z T,
      ∀ v, ‖(archPairCurve p v).a₄‖ ≤ C*(archQuarticScale K Z)^2 ∧
           ‖(archPairCurve p v).a₆‖ ≤ C*(archQuarticScale K Z)^3 := by
  obtain ⟨C,hc,hb⟩ := archShell_anisotropic_box (K:=K)
  refine ⟨C,hc,?_⟩
  intro Z T hZ p hp v
  obtain ⟨ha,hd⟩ := hb Z hZ p ⟨hp.1,hp.2.1,Set.mem_univ _⟩
  have hn : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have h2 : (archQuarticScale K Z)^2 = Z^(1/(3*(Module.finrank ℚ K:ℝ))) := by
    rw [archQuarticScale,←Real.rpow_mul_natCast hZ.le]
    congr 1
    push_cast
    field_simp
    norm_num
  have h3 : (archQuarticScale K Z)^3 = Z^(1/(2*(Module.finrank ℚ K:ℝ))) := by
    rw [archQuarticScale,←Real.rpow_mul_natCast hZ.le]
    congr 1
    push_cast
    field_simp
    norm_num
  have he (x : mixedSpace K) : normAtPlace v x ≤ ‖x‖ := by
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun w : InfinitePlace K => normAtPlace w x) (Finset.mem_univ v)
  simp only [archPairCurve,archCompletionOfMixed_norm,h2,h3]
  exact ⟨(he _).trans ha,(he _).trans hd⟩

/-- A uniform coefficient box for the actual window on any compact family of g.
The conductor upper bound T, sign pattern and orbit label do not enter the constant. -/
theorem archWindowCut_box (G : Set (QuarticArchGroup K)) (hG : IsCompact G) :
    ∃ R : ℝ, 0 < R ∧ ∀ g ∈ G, ∀ (σ b : ArchSectionLabels K) (Z T : ℝ), 0 < Z →
      ∀ f : QuarticArchSpace K, archWindowCut σ b Z T (archQuarticScale K Z)
        (archActionMatrix g⁻¹) (quarticArchComplexCoefficients f) →
      ∀ v i, ‖(f v).coeffs i‖ ≤ R*archQuarticScale K Z := by
  obtain ⟨C,hc,hb⟩ := archQuarticScale_bounds (K:=K)
  obtain ⟨D,hd,hw⟩ := quarticArchSmallWindowOrbit_bound (K:=K)
  obtain ⟨L,hl,hg⟩ := quarticArchCompact_action_bound G hG
  have hc' := zero_lt_one.trans_le hc
  refine ⟨L*D*(6*(1+2*C)),by positivity,?_⟩
  intro g hg' σ b Z T hZ f hf
  let s := archQuarticScale K Z
  have hs : 0 < s := archQuarticScale_pos K hZ
  obtain ⟨p,hp,c,_,_,h⟩ := (archWindowCut_iff σ b Z T s hs g f).mp hf
  let : ∀ v, (archPairCurve p v).IsElliptic :=
    archPairCurve_elliptic p (fun v => (hp.1.1 v).2.2)
  have hB := uniformArchTuple_bound (archPairCurve p) s hs C
    (fun v => (hb Z T hZ p hp v).1) (fun v => (hb Z T hZ p hp v).2) c
  have hC := hg g hg' (g⁻¹ • f) _ (hw _ _ hB _ h)
  rw [smul_inv_smul] at hC
  intro v i
  exact (hC v i).trans_eq (by unfold s; ring)

abbrev ArchQuarticMixed (K : Type) [Field K] [NumberField K] := Fin 5 → mixedSpace K
abbrev ArchQuarticIndex (K : Type) [Field K] [NumberField K] := Fin 5 × index K

def archQuarticOfMixed (a : ArchQuarticMixed K) : QuarticArchSpace K :=
  fun v => BinaryQuartic.ofCoeffs (fun i => archCompletionOfMixed v (a i))

def archQuarticMixedCoeffs (a : ArchQuarticMixed K) : QuarticArchComplexCoefficients K :=
  fun v i => archMixedLinear v (a i)

theorem archQuarticOfMixed_coeffs (a : ArchQuarticMixed K) :
    quarticArchComplexCoefficients (archQuarticOfMixed a) = archQuarticMixedCoeffs a := by
  funext v i
  have he (r : BinaryQuartic v.Completion) : (r.map (Completion.extensionEmbedding v)).coeffs i =
      Completion.extensionEmbedding v (r.coeffs i) := by fin_cases i <;> rfl
  simp only [quarticArchComplexCoefficients,archQuarticOfMixed,archQuarticMixedCoeffs,he,
    BinaryQuartic.coeffs_ofCoeffs,archCompletionOfMixed_apply]

theorem archQuarticOfMixed_rational (f : BinaryQuartic K) :
    archQuarticOfMixed (fun i => mixedEmbedding K (f.coeffs i)) = quarticArchEmbedding f := by
  funext v
  simp only [archQuarticOfMixed,archCompletionOfMixed_rational,quarticArchEmbedding]
  rfl

theorem archMixedCut_box (G : Set (QuarticArchGroup K)) (hG : IsCompact G) :
    ∃ R : ℝ, 0 < R ∧ ∀ g ∈ G, ∀ (σ b : ArchSectionLabels K) (Z T : ℝ), 0 < Z →
      ∀ a : ArchQuarticMixed K, archWindowCut σ b Z T (archQuarticScale K Z)
        (archActionMatrix g⁻¹) (archQuarticMixedCoeffs a) →
      ∀ v i, normAtPlace v (a i) ≤ R*archQuarticScale K Z := by
  obtain ⟨R,hr,hb⟩ := archWindowCut_box G hG
  refine ⟨R,hr,?_⟩
  intro g hg σ b Z T hZ a ha v i
  rw [←archQuarticOfMixed_coeffs] at ha
  simpa only [archQuarticOfMixed,BinaryQuartic.coeffs_ofCoeffs,archCompletionOfMixed_norm]
    using hb g hg σ b Z T hZ _ ha v i

end SelmerRank.QuarticPoint
