import SelmerRank.QuarticLocalInvariantBase
import SelmerRank.QuarticLocalOrbitArrival
import SelmerRank.QuarticLocalArrivalPartition

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite WeierstrassCurve MulAction Set
open scoped Classical MatrixGroups NumberField Topology ENNReal

namespace SelmerRank.QuarticPoint
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
variable (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic]

def localOrbitClass (f : SolubleFiber W) : SolubleOrbit W :=
  Quotient.mk (quarticRationalOrbitSetoid quarticLocalSoluble) f

omit [W.IsShortNF] [W.IsElliptic] in
theorem localOrbitClass_eq_iff (f g : SolubleFiber W) :
    localOrbitClass v W f=localOrbitClass v W g ↔
      ∃ u : LocalQuarticPGL v,u • f.val.val=g.val.val := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Quotient.exact h
    exact ⟨op (ProjGenLinGroup.mk u),by rw [quarticProjective_smul_mk]; exact hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective u.unop
    have he : op (ProjGenLinGroup.mk g)=u := unop_injective hg
    rw [←he,quarticProjective_smul_mk] at hu
    exact Quotient.sound ⟨g,hu⟩

omit [W.IsShortNF] [W.IsElliptic] in
theorem localOrbit_integralRepresentative (hA : localValuation v W.a₄≤1)
    (hB : localValuation v W.a₆≤1) (o : SolubleOrbit W) :
    ∃ r : SolubleFiber W,localOrbitClass v W r=o ∧ r.val.val.IsLocalIntegral v := by
  let f := o.out
  have hAf : localValuation v f.val.val.normalizedA≤1 := f.val.property.1.symm ▸ hA
  have hBf : localValuation v f.val.val.normalizedB≤1 := f.val.property.2.1.symm ▸ hB
  obtain ⟨u,hu⟩ := quarticLocalOrbit_integral_arrival v f.val.val
    f.val.property.2.2 f.property hAf hBf
  obtain ⟨g,hg⟩ := ProjGenLinGroup.mk_surjective u.unop
  have hg' : op (ProjGenLinGroup.mk g)=u := unop_injective hg
  have hinv := f.val.val.normalized_transform g.val g.det_ne_zero
  let r : SolubleFiber W := ⟨⟨f.val.val.transform g.val,
    hinv.1.trans f.val.property.1,hinv.2.1.trans f.val.property.2.1,
    hinv.2.2.mpr f.val.property.2.2⟩,
    (quarticLocalSoluble_transform_iff f.val.val g).mpr f.property⟩
  refine ⟨r,?_,?_⟩
  · have he : localOrbitClass v W f=localOrbitClass v W r :=
      Quotient.sound ⟨g,rfl⟩
    exact he.symm.trans (Quotient.out_eq o)
  · rw [←hg',quarticProjective_smul_mk] at hu
    exact hu

omit [W.IsShortNF] [W.IsElliptic] in
theorem localOrbit_integralOrbits_disjoint (f g : SolubleFiber W)
    (h : localOrbitClass v W f≠localOrbitClass v W g) :
    Disjoint (quarticLocalIntegralOrbit v f.val.val) (quarticLocalIntegralOrbit v g.val.val) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,he⟩ ⟨w,hw,hx⟩
  have hfg : u • f.val.val=w • g.val.val :=
    (BinaryQuartic.ofCoeffs_coeffs _).symm.trans
      ((congrArg BinaryQuartic.ofCoeffs (he.trans hx.symm)).trans (BinaryQuartic.ofCoeffs_coeffs _))
  apply h ((localOrbitClass_eq_iff v W f g).mpr ?_)
  refine ⟨w⁻¹*u,?_⟩
  rw [mul_smul,hfg,inv_smul_smul]

omit [W.IsShortNF] [W.IsElliptic] in
theorem localOrbit_weightFiber_cover
    (A : IntegralContent K) (c : ℕ)
    (R : SolubleOrbit W→SolubleFiber W) (hR : ∀ o,localOrbitClass v W (R o)=o)
    (hp : (![W.a₄,W.a₆] : Fin 2→LocalField v)∈quarticLocalInvariantBase v c)
    (x : Fin 5→LocalIntegers v) (hx : quarticLocalVectorPair v x=![W.a₄,W.a₆])
    (hw : quarticVectorPlaceWeight v A x≠0) :
    ∃ o : SolubleOrbit W,(fun i=>(x i:LocalField v))∈quarticLocalIntegralOrbit v (R o).val.val := by
  let f := quarticLocalVectorModel v x
  have hinv : quarticNormalizedInvariantPair f=![W.a₄,W.a₆] := hx
  have hn : f.nonsingular := (quarticNormalizedPair_mem_base v c f).mp
    (by rw [hinv]; exact hp) |>.1
  have hsol : quarticLocalSoluble f := by
    by_contra h
    apply hw
    change quarticPlaceWeight v (contentAt A v) f=0
    unfold quarticPlaceWeight
    exact ite_eq_right (fun h' => h h'.2.2.2.2)
  have hA : f.normalizedA=W.a₄ := congrFun hinv 0
  have hB : f.normalizedB=W.a₆ := congrFun hinv 1
  let t : SolubleFiber W := ⟨⟨f,hA,hB,hn⟩,hsol⟩
  let o := localOrbitClass v W t
  obtain ⟨g,hg⟩ := (localOrbitClass_eq_iff v W (R o) t).mp (hR o)
  refine ⟨o,g,?_,?_⟩
  · rw [hg]
    exact quarticLocalVectorModel_integral v x
  · rw [hg]
    exact BinaryQuartic.coeffs_ofCoeffs _

theorem localOrbit_representatives_mass [Finite (SolubleOrbit W)]
    (R : SolubleOrbit W→SolubleFiber W) (hM : MattuckInput K) :
    (∑' o : SolubleOrbit W,
      (Nat.card (stabilizer (LocalQuarticPGL v) (R o).val.val):ℝ≥0∞)⁻¹)=
      ENNReal.ofReal (primeNorm v ^ localNatOrder v 2) := by
  rw [←solubleOrbit_mass_finitePlace_ennreal v hM W]
  congr 1
  funext o
  rw [solubleStabilizer_card W (R o),solubleStabilizer_card W o.out]

end SelmerRank.QuarticPoint
