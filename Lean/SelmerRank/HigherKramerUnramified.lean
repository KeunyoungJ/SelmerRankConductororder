import SelmerRank.HigherHilbertExtension
import SelmerRank.HigherRamifiedResidue

/-! At a nonsquare residue unit, the integral quadratic basis reduces
to a basis of the residue extension. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A
local notation "w" => localValuation v
local instance kramerLocalChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

variable (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
variable (B : ValuationSubring (QuadraticField d h))
    (hB : B.comap (algebraMap (LocalField v) (QuadraticField d h)) = LocalIntegers v)

def kramerIntegralMap : A →+* B :=
  ((i).comp (A).subtype).codRestrict B.toSubring (fun a =>
    show (a:F) ∈ B.comap i from by rw [hB]; exact a.property)

theorem kramer_integral_local : IsLocalHom (kramerIntegralMap v d h B hB) := by
  constructor
  intro a ha
  have h₁ : i (a:F)⁻¹ ∈ B := by
    rw [map_inv₀,←B.valuation_le_one_iff,map_inv₀]
    rw [show B.valuation (i (a:F)) = 1 from (B.valuation_eq_one_iff _).mp ha,inv_one]
  have h₂ : (a:F)⁻¹ ∈ A := (congrArg (fun T : ValuationSubring F => (a:F)⁻¹ ∈ T) hB).mp h₁
  have h₀ : (a:F) ≠ 0 := by
    intro e
    have he : B.valuation (i (a:F)) = 1 := (B.valuation_eq_one_iff _).mp ha
    rw [e,map_zero,map_zero] at he
    exact zero_ne_one he
  let b : A := ⟨_,h₂⟩
  have hb : a*b = 1 := Subtype.ext (mul_inv_cancel₀ h₀)
  exact ⟨⟨a,b,hb,(mul_comm b a).trans hb⟩,rfl⟩

def kramerResidueMap : k →+* IsLocalRing.ResidueField B :=
  letI := kramer_integral_local v d h B hB
  IsLocalRing.ResidueField.map (kramerIntegralMap v d h B hB)

include hB in
theorem kramer_root_integral (a : A) (ha : (a:F) = d.val) : r ∈ B := by
  have he : r^2 ∈ B := by
    rw [quadraticRoot_sq d h,←ha]
    exact (kramerIntegralMap v d h B hB a).property
  rw [←B.valuation_le_one_iff,map_pow] at he
  exact (B.valuation_le_one_iff _).mp (le_of_not_gt fun ht => he.not_gt (one_lt_pow₀ ht (by decide)))

theorem kramer_residue_linear {z : IsLocalRing.ResidueField B} (a : A)
    (ha : ¬ IsSquare (φ a)) (hz : z^2 = kramerResidueMap v d h B hB (φ a))
    (x y : k) (he : kramerResidueMap v d h B hB x + kramerResidueMap v d h B hB y * z = 0) :
    x = 0 ∧ y = 0 := by
  let g := kramerResidueMap v d h B hB
  have hy : y = 0 := by
    by_contra hn
    have ht : z = g (-x/y) := by
      rw [map_div₀,map_neg,eq_div_iff ((_root_.map_ne_zero g).mpr hn),mul_comm]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
    rw [ht,←map_pow] at hz
    exact ha ⟨-x/y,by rw [←pow_two]; exact (g).injective hz.symm⟩
  rw [hy,map_zero,zero_mul,add_zero] at he
  exact ⟨(map_eq_zero g).mp he,hy⟩

include hB in
theorem kramer_basis_integral (a : A) (ha : (a:F) = d.val) (hn : ¬IsSquare (φ a))
    (x y : F) (he : i x + i y*r ∈ B) : x ∈ A ∧ y ∈ A := by
  let g := kramerIntegralMap v d h B hB
  let z : B := ⟨r,kramer_root_integral v d h B hB a ha⟩
  let ψ := IsLocalRing.residue B
  let β := kramerResidueMap v d h B hB
  have hz : (ψ z)^2 = β (φ a) := by
    rw [←map_pow]
    change ψ (z^2) = ψ (g a)
    exact congrArg ψ (Subtype.ext ((quadraticRoot_sq d h).trans (congrArg i ha.symm)))
  have hd (u : F) (hu : 1 < w u) (hx : w x ≤ w u) (hy : w y ≤ w u) :
      w x < w u ∧ w y < w u := by
    have hu₀ : u ≠ 0 := (w).ne_zero_iff.mp (zero_lt_one.trans hu).ne'
    have h₁ : B.valuation (i u) > 1 := by
      apply lt_of_not_ge
      intro h'
      have h₂ : u ∈ B.comap i := (B.valuation_le_one_iff _).mp h'
      rw [hB] at h₂
      exact hu.not_ge h₂
    let b : A := ⟨x/u,by change w (x/u) ≤ 1; rw [map_div₀,div_le_one₀ ((w).pos_iff.mpr hu₀)]; exact hx⟩
    let c : A := ⟨y/u,by change w (y/u) ≤ 1; rw [map_div₀,div_le_one₀ ((w).pos_iff.mpr hu₀)]; exact hy⟩
    have h₃ : ψ (g b + g c * z) = 0 := by
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      apply (B.valuation_lt_one_iff _).mpr
      change B.valuation (i (x/u) + i (y/u)*r) < 1
      rw [map_div₀,map_div₀,show i x / i u + i y / i u * r = (i x + i y*r) / i u by ring,
        map_div₀,div_lt_one₀ (zero_lt_one.trans h₁)]
      exact lt_of_le_of_lt ((B.valuation_le_one_iff _).mpr he) h₁
    rw [map_add,map_mul] at h₃
    have ht := kramer_residue_linear v d h B hB a hn hz (φ b) (φ c) h₃
    have hh (s : F) (hs : w s ≤ w u) (b : A) (hb : (b:F) = s/u) (h₄ : φ b = 0) :
        w s < w u := by
      have he' := (A).valuation_lt_one_iff b |>.mp ((IsLocalRing.residue_eq_zero_iff _).mp h₄)
      have h₅ : w (s/u) < 1 := by
        apply lt_of_le_of_ne
        · rw [map_div₀,div_le_one₀ ((w).pos_iff.mpr hu₀)]
          exact hs
        · intro hh'
          rw [←hb] at hh'
          exact he'.ne ((A).valuation_eq_one_iff b |>.mp (adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hh'))
      rw [map_div₀,div_lt_one₀ ((w).pos_iff.mpr hu₀)] at h₅
      exact h₅
    exact ⟨hh _ hx b rfl ht.1,hh _ hy c rfl ht.2⟩
  change w x ≤ 1 ∧ w y ≤ 1
  rcases le_total (w x) (w y) with ht|ht
  · have hy : w y ≤ 1 := le_of_not_gt fun h' => (hd y h' ht le_rfl).2.false
    exact ⟨ht.trans hy,hy⟩
  · have hx : w x ≤ 1 := le_of_not_gt fun h' => (hd x h' le_rfl ht).1.false
    exact ⟨hx,ht.trans hx⟩

include hB in
theorem kramer_residue_onto (a : A) (ha : (a:F) = d.val) (hn : ¬IsSquare (φ a))
    (x : IsLocalRing.ResidueField B) :
    ∃ b c : A, x = kramerResidueMap v d h B hB (φ b) +
      kramerResidueMap v d h B hB (φ c) * IsLocalRing.residue B ⟨r,kramer_root_integral v d h B hB a ha⟩ := by
  obtain ⟨u,rfl⟩ := IsLocalRing.residue_surjective (R:=B) x
  obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
  obtain ⟨b,c,he,_⟩ := hilbert_coordinates d h σ hσ u.val
  obtain ⟨hb,hc⟩ := kramer_basis_integral v d h B hB a ha hn b c (he ▸ u.property)
  refine ⟨⟨b,hb⟩,⟨c,hc⟩,?_⟩
  change IsLocalRing.residue B u = IsLocalRing.residue B (kramerIntegralMap v d h B hB ⟨b,hb⟩) +
    IsLocalRing.residue B (kramerIntegralMap v d h B hB ⟨c,hc⟩) * _
  rw [←map_mul,←map_add]
  exact congrArg _ (Subtype.ext he)

include hB in
theorem kramer_residue_basis (a : A) (ha : (a:F) = d.val) (hn : ¬IsSquare (φ a)) :
    letI := (kramerResidueMap v d h B hB).toAlgebra
    Module.finrank k (IsLocalRing.ResidueField B) = 2 := by
  let g := kramerResidueMap v d h B hB
  let := g.toAlgebra
  let z := IsLocalRing.residue B ⟨r,kramer_root_integral v d h B hB a ha⟩
  let T := IsLocalRing.ResidueField B
  have hz : z^2 = g (φ a) := by
    unfold z
    rw [←map_pow]
    change IsLocalRing.residue B _ = IsLocalRing.residue B (kramerIntegralMap v d h B hB a)
    exact congrArg _ (Subtype.ext ((quadraticRoot_sq d h).trans (congrArg i ha.symm)))
  let f : (k × k) →ₗ[k] T := {
    toFun := fun x => g x.1 + g x.2 * z
    map_add' := fun x y => by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
    map_smul' := fun c x => by
      change g (c*x.1) + g (c*x.2) * z = g c * (g x.1 + g x.2*z)
      rw [map_mul,map_mul]; ring }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,y⟩ h'
    exact Prod.ext (kramer_residue_linear v d h B hB a hn hz x y h').1
      (kramer_residue_linear v d h B hB a hn hz x y h').2
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨b,c,hx⟩ := kramer_residue_onto v d h B hB a ha hn x
    exact ⟨(φ b,φ c),hx.symm⟩
  exact (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq.symm.trans (by rw [Module.finrank_prod]; simp)

end SelmerRank.HigherRecord

