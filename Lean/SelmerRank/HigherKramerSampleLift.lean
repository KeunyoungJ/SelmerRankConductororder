import SelmerRank.HigherKramerSecantLift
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
local instance kramerSampleLiftChar (v : FinitePrime K) : CharZero (LocalField v) :=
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
theorem kramer_sample_lift (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : A) (ha : (d:F) = a.val) (hn : ¬IsSquare (φ d))
    (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic]
    (p q r b : A) (hp : (p:F) = W.a₄) (hq : (q:F) = W.a₆)
    (hr : φ r ^ 3 + φ p * φ r + φ q = 0)
    (hb : 3 * φ r + 2 * φ b = 0) (hb' : φ b ≠ 0) (hd : 3 * φ r ^ 2 + 4 * φ p = 0) :
    ∃ x : A, ∃ y : F, ∃ hxy : W.toAffine.Nonsingular x.val y,
      Affine.Point.some _ _ hxy ∈ (ellipticNorm («L»:=L) W).range ∧
      ¬ IsSquare (φ x - φ r - φ b) := by
  let := (g).toAlgebra
  have h₂ := tameResidue_two_ne_zero v hv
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
  let x := g (φ r)+t^2
  let y := t*(t^2-g (φ b))
  have hy : y^2 = x^3+g (φ p)*x+g (φ q) := by
    have hr' := congrArg g hr
    have hb₁ := congrArg g hb
    have hd' := congrArg g hd
    simp only [map_add,map_mul,map_pow,map_zero,map_ofNat] at hr' hb₁ hd'
    unfold x y
    apply mul_left_cancel₀ (show (4:T) ≠ 0 by rw [show (4:T) = 2^2 by ring]; exact pow_ne_zero _ h₂')
    linear_combination -4*hr' + (t^2*(2*g (φ b)-3*g (φ r))-4*t^4)*hb₁ - t^2*hd'
  obtain ⟨X,Y,hX,hY,hXY⟩ := kramer_point_lift v a h B hB d ha hn p q x y hy
    (Or.inr (mul_ne_zero h₂' ht'))
  have hu := kramer_conjugate_integral v a h B hB d ha hn σ
  let Z : B := ⟨σ X.val,(hu _).mpr X.property⟩
  let U : B := ⟨σ Y.val,(hu _).mpr Y.property⟩
  have hZ : ψ Z = g (φ r)+(τ t)^2 := by
    rw [←hes X.val X.property Z.property,hX,show x = g (φ r)+t^2 from rfl,map_add,map_pow]
    exact congrArg (·+(τ t)^2) (τ.commutes _)
  have hU : ψ U = τ t*((τ t)^2-g (φ b)) := by
    rw [←hes Y.val Y.property U.property,hY,show y = t*(t^2-g (φ b)) from rfl,map_mul,map_sub,map_pow]
    exact congrArg (fun u => τ t * ((τ t)^2-u)) (τ.commutes _)
  have hne : ψ X ≠ ψ Z := by
    rw [hX,hZ]
    exact fun e => ht (add_left_cancel e)
  have hxy : (W⁄L).toAffine.Nonsingular X.val Y.val := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero (W⁄L).Δ'.ne_zero).mp
    rw [Affine.equation_iff]
    have hh := congrArg B.subtype hXY
    rw [map_pow,map_add,map_add,map_pow,map_mul] at hh
    change Y.val^2 = X.val^3+i (p:F)*X.val+i (q:F) at hh
    rw [hp,hq] at hh
    simpa [WeierstrassCurve.baseChange] using hh
  obtain ⟨u,w,hw,hN,hw'⟩ := kramer_secant_lift v a h B hB W σ hσ X Y Z U rfl rfl hxy hne
  refine ⟨u,w,hw,⟨_,hN⟩,ht'' _ ?_⟩
  change g (φ u-φ r-φ b) = _
  rw [map_sub,map_sub,hw',hX,hY,hZ,hU]
  have hb₂ : 3*g (φ r)+2*g (φ b) = 0 := by
    simpa [map_ofNat] using congrArg g hb
  exact kramer_residue_coordinate _ _ _ _ hb₂ ht

end SelmerRank.HigherRecord

