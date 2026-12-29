import SelmerRank.HigherKramerScale
import SelmerRank.HigherKramerUnramifiedNorm
import SelmerRank.HigherHilbertIndex

/-! Normalizing an arbitrary even-order nonsquare to a nonsquare
residue unit at a place away from six. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v
local instance kramerUnitChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_unit_parameter (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (he : (2:ℤ) ∣ (w d.val).log) :
    ∃ t e : Fˣ, d = t^2 * e ∧ w e.val = 1 ∧
      (∀ x : F, x^2 ≠ e.val) ∧
      ∃ b : A, (b:F) = e.val ∧ ¬ IsSquare (φ b) := by
  obtain ⟨m,hm⟩ := he
  let t := (finiteUnitsMap v (globalUniformizer v)) ^ (-m)
  let e := d / t^2
  have he' : d = t^2 * e := by
    unfold e
    rw [div_eq_mul_inv,mul_comm d,←mul_assoc,mul_inv_cancel,one_mul]
  have hu : w e.val = 1 := by
    rw [show e = d / t^2 from rfl,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val,←div_eq_mul_inv,map_div₀,map_pow,
      ←WithZero.exp_log ((w).ne_zero_iff.mpr d.ne_zero),hm,
      hilbert_uniformizer_value,←WithZero.exp_nsmul,←WithZero.exp_sub,←WithZero.exp_zero,
      WithZero.exp_injective.eq_iff,nsmul_eq_mul]
    omega
  have h' : ∀ x : F, x^2 ≠ e.val := by
    intro x hx
    apply h (t.val*x)
    rw [mul_pow,hx,he',Units.val_mul,Units.val_pow_eq_pow_val]
  let a : A := ⟨e.val,hu.le⟩
  refine ⟨t,e,he',hu,h',a,rfl,fun h₀ => ?_⟩
  obtain ⟨x,hx⟩ := local_residue_square_lift v hv a ((localResidue_nonzero_iff_valuation_one v a).mpr hu) h₀
  exact h' x hx

theorem kramer_norm_even (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (he : (2:ℤ) ∣ (w d.val).log)
    (p : A × A) (hg : w (localEquation v p).Δ = 1) :
    Function.Surjective (ellipticNorm (L:=QuadraticField d h) (localEquation v p)) := by
  obtain ⟨t,e,ht,_,he',a,ha,hn⟩ := kramer_unit_parameter v hv d h he
  let W : WeierstrassCurve A := ⟨0,0,0,p.1,p.2⟩
  let : W.IsShortNF := ⟨rfl,rfl,rfl⟩
  let : W.IsElliptic := good_short_model v p hg
  obtain ⟨B,hB⟩ := exists_valuationSubring_extension (L:=QuadraticField e he') A
  exact kramer_norm_surjective_scale d e t h he' ht _ (kramer_norm_surjective v e he' B hB W hv a ha hn)

theorem kramer_even_unit_bit (hv : (6:𝓞 K) ∉ v.asIdeal) (d : Fˣ)
    (h : ∀ x : F, x^2 ≠ d.val) (he : (2:ℤ) ∣ (w d.val).log)
    (a : Fˣ) (ha : w a.val = 1) : normBit d a = 0 := by
  obtain ⟨t,e,ht,hu,_,_⟩ := kramer_unit_parameter v hv d h he
  rw [ht,mul_comm,normBit_square_mul]
  exact (normBit_eq_zero _ _).mpr (hilbert_unit_norm v hv e a hu ha)

end SelmerRank.HigherRecord

