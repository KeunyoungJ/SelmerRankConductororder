import SelmerRank.QuarticSmoothTransform
import SelmerRank.QuarticSmoothDoubleRoot
import SelmerRank.QuarticLocalCoset

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField

namespace SelmerRank

variable {R S : Type} [CommRing R] [CommRing S]

theorem BinaryQuartic.map_substitute (f : BinaryQuartic R) (φ : R →+* S) (a b c d : R) :
    (f.substitute a b c d).map φ=(f.map φ).substitute (φ a) (φ b) (φ c) (φ d) := by
  simp [BinaryQuartic.map,BinaryQuartic.substitute,map_add,map_mul,map_pow,map_ofNat]

theorem BinaryQuartic.map_scaleCoeffs (f : BinaryQuartic R) (φ : R →+* S) (t : R) :
    (f.scaleCoeffs t).map φ=(f.map φ).scaleCoeffs (φ t) := by
  simp [BinaryQuartic.map,BinaryQuartic.scaleCoeffs,map_mul]

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localQuarticResidue (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) :
    BinaryQuartic (LocalResidue v) :=
  (f.integralLift v hf).map (IsLocalRing.residue (LocalIntegers v))

def localQuarticSmooth (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v) : Prop :=
  ∃ i, (localQuarticResidue v f hf).gradientDisc i≠0

def localGL2Residue (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    Matrix (Fin 2) (Fin 2) (LocalResidue v) :=
  fun i j => IsLocalRing.residue _ (⟨g i j,hg.1 i j⟩:LocalIntegers v)

theorem localGL2Residue_det_ne_zero (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    (localGL2Residue v g hg).det≠0 := by
  let a : LocalIntegers v := ⟨g 0 0,hg.1 0 0⟩
  let b : LocalIntegers v := ⟨g 0 1,hg.1 0 1⟩
  let c : LocalIntegers v := ⟨g 1 0,hg.1 1 0⟩
  let d : LocalIntegers v := ⟨g 1 1,hg.1 1 1⟩
  have he : localValuation v (↑(a*d-b*c):LocalField v)=1 := by
    change localValuation v (g 0 0*g 1 1-g 0 1*g 1 0)=1
    rw [← Matrix.det_fin_two,hg.2]
  have hu := (adicCompletionIntegers.isUnit_iff_valued_eq_one).mpr he
  rw [Matrix.det_fin_two]
  change (IsLocalRing.residue _) a * (IsLocalRing.residue _) d -
      (IsLocalRing.residue _) b * (IsLocalRing.residue _) c ≠ 0
  rw [← map_mul,← map_mul,← map_sub]
  exact (hu.map (IsLocalRing.residue _)).ne_zero

theorem localQuarticResidue_transform (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    localQuarticResidue v (f.transform g) (f.transform_localGL2_integral v hf g hg)=
      (localQuarticResidue v f hf).transform (localGL2Residue v g hg) := by
  let a : LocalIntegers v := ⟨g 0 0,hg.1 0 0⟩
  let b : LocalIntegers v := ⟨g 0 1,hg.1 0 1⟩
  let c : LocalIntegers v := ⟨g 1 0,hg.1 1 0⟩
  let d : LocalIntegers v := ⟨g 1 1,hg.1 1 1⟩
  let t : LocalIntegers v := ⟨g.det⁻¹,by change localValuation v g.det⁻¹≤1; rw [map_inv₀,hg.2,inv_one]⟩
  let φ := IsLocalRing.residue (LocalIntegers v)
  have ht : t*(a*d-b*c)=1 := by
    apply Subtype.ext
    change g.det⁻¹*(g 0 0*g 1 1-g 0 1*g 1 0)=1
    rw [← Matrix.det_fin_two,inv_mul_cancel₀ (localGL2_det_ne_zero v hg)]
  have ht' : φ t=(localGL2Residue v g hg).det⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (localGL2Residue_det_ne_zero v g hg)).mpr
    rw [Matrix.det_fin_two]
    change φ t*(φ a*φ d-φ b*φ c)=1
    rw [← map_mul,← map_mul,← map_sub,← map_mul,ht,map_one]
  change ((((f.integralLift v hf).substitute a b c d).scaleCoeffs (t^2)).map φ)=_
  rw [BinaryQuartic.map_scaleCoeffs,BinaryQuartic.map_substitute,map_pow,ht']
  rfl

/-- Smoothness at the residue of an integral arrival is independent of
the integral determinant-unit matrix used as its representative. -/
theorem localQuarticSmooth_transform_iff (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    localQuarticSmooth v (f.transform g) (f.transform_localGL2_integral v hf g hg) ↔
      localQuarticSmooth v f hf := by
  unfold localQuarticSmooth
  rw [localQuarticResidue_transform]
  exact BinaryQuartic.gradientDisc_nonzero_transform_iff _
    (localGL2Residue v g hg) (localGL2Residue_det_ne_zero v g hg)

end SelmerRank
