import SelmerRank.HigherKramerOddSecantLift
import SelmerRank.HigherKramerGeneralPoint
import SelmerRank.HigherKramerFiniteUnit

/-! Lift a smooth point of the residue cubic and the secant
through its conjugates. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local instance kramerOddSampleLiftChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective
variable (a : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ a.val)
local notation "L" => QuadraticField a h
local notation "i" => algebraMap F L
variable (B : ValuationSubring (QuadraticField a h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField a h)) = LocalIntegers v)
local notation "f" => kramerIntegralMap v a h B hB
local notation "g" => kramerResidueMap v a h B hB
local notation "ψ" => IsLocalRing.residue B
local notation "T" => IsLocalRing.ResidueField B

include hB in
theorem kramer_odd_sample_lift (hv : (2:LocalResidue v) ≠ 0)
    (d : A) (ha : (d:F) = a.val) (hn : ¬IsSquare (φ d))
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (r : F) (hr : shortRhs W r = 0) (e c b : A)
    (he : e.val = 3*r) (hc : c.val = 3*r^2+W.a₄)
    (hb : φ e + 2 * φ b = 0) (hb' : φ b ≠ 0) (hd : φ c = (φ b)^2) :
    ∃ x : A, ∃ y : F, ∃ hxy : W.toAffine.Nonsingular (x.val+r) y,
      Affine.Point.some _ _ hxy ∈ (ellipticNorm («L»:=L) W).range ∧
      ¬ IsSquare (φ x - φ b) := by
  let := (g).toAlgebra
  have h₂ := hv
  have hf := kramer_residue_basis v a h B hB d ha hn
  let : FiniteDimensional k T := Module.finite_of_finrank_pos (by rw [hf]; decide)
  let : Fintype k := Fintype.ofFinite _
  let z := ψ ⟨quadraticRoot a h,kramer_root_integral v a h B hB d ha⟩
  let : Finite T := Finite.of_surjective (fun x : k × k => g x.1 + g x.2 * z) (by
    intro x
    obtain ⟨b,c,he⟩ := kramer_residue_onto v a h B hB d ha hn x
    exact ⟨(φ b,φ c),he.symm⟩)
  let : Fintype T := Fintype.ofFinite _
  have hk : ringChar k ≠ 2 := fun e => h₂ (by exact_mod_cast (ringChar.spec k 2).mpr (by rw [e]))
  have h₂' : (2:T) ≠ 0 := by rw [←map_ofNat g 2]; exact (map_ne_zero g).mpr h₂
  have hl : ringChar T ≠ 2 := fun e => h₂' (by exact_mod_cast (ringChar.spec T 2).mpr (by rw [e]))
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut a h
  obtain ⟨τ,hτ,hes⟩ := kramer_conjugate_residue v a h B hB d ha hn σ hσ h₂
  obtain ⟨s,hs⟩ := kramer_finite_unit hf hk hl _ hb'
  obtain ⟨t,ht,ht',ht''⟩ := kramer_residue_sample hf hk hl h₂' τ hτ _ hb' s hs
  let x := t^2
  let y := t*(t^2-g (φ b))
  have hy : y^2 = x^3+g (φ e)*x^2+g (φ c)*x+g (φ 0) := by
    have hb₁ := congrArg g hb
    simp only [map_add,map_mul,map_ofNat,map_zero] at hb₁
    unfold x y
    rw [hd,map_pow,map_zero,map_zero]
    linear_combination -t^4*hb₁
  obtain ⟨X,Y,hX,hY,hXY⟩ := kramer_general_point_lift v a h B hB d ha hn e c 0 x y hy
    (Or.inr (mul_ne_zero h₂' ht'))
  have hu := kramer_conjugate_integral v a h B hB d ha hn σ
  let Z : B := ⟨σ X.val,(hu _).mpr X.property⟩
  let U : B := ⟨σ Y.val,(hu _).mpr Y.property⟩
  have hZ : ψ Z = (τ t)^2 := by
    rw [←hes X.val X.property Z.property,hX,show x = t^2 from rfl,map_pow]
  have hU : ψ U = τ t*((τ t)^2-g (φ b)) := by
    rw [←hes Y.val Y.property U.property,hY,show y = t*(t^2-g (φ b)) from rfl,map_mul,map_sub,map_pow]
    exact congrArg (fun u => τ t * ((τ t)^2-u)) (τ.commutes _)
  have hne : ψ X ≠ ψ Z := by
    rw [hX,hZ]
    exact ht
  have hxy : (W⁄L).toAffine.Nonsingular (X.val+i r) Y.val := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero (W⁄L).Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    have hh := congrArg B.subtype hXY
    rw [map_pow,map_add,map_add,map_add,map_pow,map_mul,map_pow,map_mul,map_zero] at hh
    change Y.val^2 = X.val^3+i (e:F)*X.val^2+i (c:F)*X.val+0 at hh
    rw [he,hc,map_mul,map_ofNat,map_add,map_mul,map_ofNat,map_pow] at hh
    have hr' := congrArg i hr
    simp only [shortRhs,map_add,map_mul,map_pow,map_zero] at hr'
    simp [WeierstrassCurve.baseChange]
    change Y.val^2=(X.val+i r)^3+i W.a₄*(X.val+i r)+i W.a₆
    linear_combination hh - hr'
  obtain ⟨u,w,hw,hN,hw'⟩ := kramer_odd_secant_lift v a h B hB W r e he σ hσ X Y Z U rfl rfl hxy hne
  refine ⟨u,w,hw,⟨_,hN⟩,ht'' _ ?_⟩
  change g (φ u-φ b) = _
  rw [map_sub,hw',hX,hY,hZ,hU]
  have hb₂ : g (φ e)+2*g (φ b) = 0 := by
    simpa [map_ofNat] using congrArg g hb
  exact kramer_odd_residue_coordinate _ _ _ _ hb₂ ht

end SelmerRank.HigherRecord
