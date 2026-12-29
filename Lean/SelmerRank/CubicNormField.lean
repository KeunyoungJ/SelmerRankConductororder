import SelmerRank.CubicDivisor
import SelmerRank.CubicUnitRatio

/-! The local norm condition now implies the global field norm subject
to the upper bound on the actual fixed divisor quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped NumberField
namespace SelmerRank.CubicDivisor
open CubicTameNorm CubicNormIndex

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] (hd : Module.finrank K L = 3)
    (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
local notation "S" => ramified K L
local notation "t" => action S hd (ramified_three hd) σ
local notation "s" => onUnits σ

include hd hσ in
theorem diagonal_unit_ratio :
    unitIndex (diagonal S).ker (cyclicNorm s) (cyclicDiff s) ≠ 0 ∧
    unitIndex (diagonal S).ker (cyclicDiff s) (cyclicNorm s) =
      3 * unitIndex (diagonal S).ker (cyclicNorm s) (cyclicDiff s) := by
  apply unit_ratio K hd σ hσ
  · rw [integralUnits_range]
    exact diagonal_ker_le S
  · rw [integralUnits_range]
    exact diagonal_ker_finite S
  · rintro _ ⟨x,hx,rfl⟩
    rw [MonoidHom.mem_ker, equivariant S hd (ramified_three hd) σ,
      show diagonal S x = 1 from hx,map_one]

include hd hσ in
theorem global_norm_of_bound
    (ht : ∀ w : FinitePrime L, (3 : 𝓞 L) ∈ w.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hQ : baseNormIndex (D:=divisor S) (diagonal S) t K ≤ 3)
    (b : Module.Basis (Fin 3) K L) (a : Kˣ)
    (ha : ∀ v : FinitePrime K, ∃ u, normAt b (algebraMap K (LocalField v)) u =
      algebraMap K (LocalField v) a) :
    ∃ x : Lˣ, Algebra.norm K (x:L) = (a:K) := by
  obtain ⟨hu,hr⟩ := diagonal_unit_ratio hd σ hσ
  exact global_norm hd σ hσ ht hu hr hQ b a ha

end SelmerRank.CubicDivisor
