import SelmerRank.LocalPolynomialLift
import SelmerRank.HigherKramerLocal

/-! Simple roots of an integral short cubic lift over the base
completion, even when the original Weierstrass equation is bad. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
open NumberField MvPolynomial Matrix
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "A" => LocalIntegers v
local notation "k" => LocalResidue v
local notation "φ" => IsLocalRing.residue A

theorem kramer_cubic_lift (a b c : A) (y : k)
    (hy : φ a * y^3 + φ b * y + φ c = 0)
    (hd : 3 * φ a * y^2 + φ b ≠ 0) :
    ∃ x : F, (a:F) * x^3 + (b:F) * x + (c:F) = 0 := by
  obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective (R:=A) y
  let p : Fin 1 → MvPolynomial (Fin 1) A := fun _ => C a * X 0 ^ 3 + C b * X 0 + C c
  let q : Fin 1 → A := fun _ => z
  have he : ∀ i, (0:Fin 1 → A) i - eval q (p i) ∈ localResidueIdeal v 1 := by
    intro i
    rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff]
    simp [p,q,hz]
    linear_combination -hy
  have hj : (Matrix.of fun i j => eval (φ ∘ q) (pderiv j (MvPolynomial.map φ (p i)))).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    simp [p,q,hz]
    convert hd using 1
    ring
  obtain ⟨u,_,hu⟩ := regularPolynomial_local_lift v p q 0 he hj
  have h := hu 0
  simp [p] at h
  refine ⟨u 0,?_⟩
  have h' := congrArg (A).subtype h
  simpa using h'

end SelmerRank.HigherRecord

