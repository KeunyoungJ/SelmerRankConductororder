import SelmerRank.HigherInertiaPrime
import SelmerRank.GlobalInertiaResidue

/-! A local integral element of the global algebraic closure has a
denominator outside the contracted residue prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] {E : Type} [NormedField E] [IsUltrametricDist E]
    [Algebra K E] (i : AlgebraicClosure K →ₐ[K] E) (v : FinitePrime K)
    (h : ∀ x : K, ‖i (algebraMap K (AlgebraicClosure K) x)‖ = ‖algebraMap K (LocalField v) x‖)
local notation "S" => 𝓞 (AlgebraicClosure K)

include h in
theorem inertia_fraction (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    (x : L) (hx : ‖i (x:AlgebraicClosure K)‖ ≤ 1) :
    ∃ n d : 𝓞 L, d ∉ (inertiaPrime i).under (𝓞 L) ∧ x*(d:L) = n := by
  let : (inertiaPrime i).IsPrime := inertia_prime_isPrime i
  let p := (inertiaPrime i).under (𝓞 L)
  let w : FinitePrime L := ⟨p,inferInstance,Ideal.ne_bot_of_mem_primesOver v.ne_bot
    ⟨inferInstance,inertia_prime_above i v h L⟩⟩
  have hw : w.valuation L x ≤ 1 := by
    by_contra! hb
    obtain ⟨n,d,hd⟩ := w.exists_primeCompl_mul_eq_of_integer x⁻¹
      (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ hb).le)
    have hn : n ∈ p := by
      apply (w.valuation_lt_one_iff_mem (K:=L) n).mp
      change w.valuation L (algebraMap (𝓞 L) L n) < 1
      rw [←hd,map_mul,map_inv₀,(w.valuation_eq_one_iff_notMem (K:=L)).mpr d.property,mul_one]
      exact inv_lt_one_of_one_lt₀ hb
    have hu := (inertia_prime_under i L n).mp hn
    have hd' : 1 ≤ ‖i (d.val:L)‖ := le_of_not_gt ((inertia_prime_under i L _).not.mp d.property)
    have he := congrArg (fun z : L => ‖i (z:AlgebraicClosure K)‖) hd
    change ‖i ((x⁻¹ * (d.val:L) : L):AlgebraicClosure K)‖ = ‖i (n:L)‖ at he
    rw [show ((x⁻¹ * (d.val:L) : L):AlgebraicClosure K) = (x:AlgebraicClosure K)⁻¹ * ((d.val:L):AlgebraicClosure K) from rfl,map_mul,map_inv₀,norm_mul,norm_inv] at he
    have hx0 : ‖i (x:AlgebraicClosure K)‖ ≠ 0 := by
      rw [ne_eq,norm_eq_zero,map_eq_zero]
      exact fun h0 => by rw [show x = 0 from Subtype.ext h0,map_zero] at hb; exact not_lt_of_ge zero_le_one hb
    exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le
      (one_le_inv₀ (lt_of_le_of_ne (norm_nonneg _) hx0.symm) |>.mpr hx) hd')) (he.trans_lt hu)
  obtain ⟨n,d,hd⟩ := w.exists_primeCompl_mul_eq_of_integer x hw
  exact ⟨n,d,d.property,hd⟩

include h in
theorem inertia_global_fraction (x : AlgebraicClosure K) (hx : ‖i x‖ ≤ 1) :
    ∃ n d : S, d ∉ inertiaPrime i ∧ x*(d:AlgebraicClosure K) = n := by
  let L := IntermediateField.adjoin K {x}
  let : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let : NumberField L := NumberField.of_module_finite K L
  obtain ⟨n,d,hd,he⟩ := inertia_fraction i v h L ⟨x,IntermediateField.mem_adjoin_simple_self K x⟩ hx
  exact ⟨algebraMap (𝓞 L) S n,algebraMap (𝓞 L) S d,hd,congrArg Subtype.val he⟩

include h in
theorem inertia_global_small (τ : GaloisAut K) (hτ : τ ∈ (inertiaPrime i).inertia (GaloisAut K))
    (x : AlgebraicClosure K) (hx : ‖i x‖ ≤ 1) : ‖i (τ x - x)‖ < 1 := by
  obtain ⟨n,d,hd,he⟩ := inertia_global_fraction i v h x hx
  have hs (a : S) : ‖i (τ a - a)‖ < 1 := by
    have hm := (inertia_prime_mem i _).mp (hτ a)
    exact hm
  have hd' : 1 ≤ ‖i (τ d)‖ := by
    have H := IsUltrametricDist.norm_add_le_max (i (τ d)) (-i (τ d - d))
    rw [show i (τ d) + -i (τ d - d) = i d by rw [map_sub]; ring,norm_neg] at H
    exact (le_max_iff.mp ((le_of_not_gt ((inertia_prime_mem i d).not.mp hd)).trans H)).resolve_right
      (not_le.mpr (hs d))
  have h1 : (τ x - x) * τ d = (τ n - n) - x * (τ d - d) := by
    rw [←he,map_mul]
    ring
  have h2 := IsUltrametricDist.norm_add_le_max (i (τ n - n)) (-i x * i (τ d - d))
  rw [neg_mul,←sub_eq_add_neg,←map_mul,←map_sub,←h1,map_mul,map_mul,norm_mul,norm_neg,norm_mul] at h2
  exact lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) hd')
    (h2.trans_lt (max_lt (hs n) ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt (hs d))))
end SelmerRank.HigherRecord

