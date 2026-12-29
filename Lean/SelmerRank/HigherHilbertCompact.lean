import SelmerRank.HigherHilbertSmall
import SelmerRank.HigherHilbertIndex

/-! Compact representatives for the multiplicative group modulo powers
of the base uniformizer and the small quadratic subgroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)
local notation "F" => LocalField v
local notation "L" => QuadraticField d h
local notation "i" => algebraMap F L
local notation "r" => quadraticRoot d h
local notation "w" => localValuation v
local notation "T" => residueThreshold
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "P" => hilbertSmall v d h hd n hn
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F L))

local notation "π" => (j) (finiteUnitsMap v (globalUniformizer v))

def hilbertShell : Set (F × F) := {x | w x.1 ≤ 1 ∧ w x.2 ≤ 1 ∧ (w x.1 = 1 ∨ w x.2 = 1)}

theorem hilbert_shell_compact : IsCompact (hilbertShell v) := by
  have h₁ : IsClosed {x : F | w x = 1} := by
    have ht : {x : F | w x = 1} = (LocalIntegers v : Set F) ∩ {x | w (x-0) ≤ T 1}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_compl_iff,sub_zero]
      change w x = 1 ↔ w x ≤ 1 ∧ ¬ w x ≤ T 1
      constructor
      · intro he
        rw [he]
        exact ⟨le_rfl,not_le.mpr (residueThreshold_lt_one (by decide))⟩
      · rintro ⟨ha,hb⟩
        have hx : w x ≠ 0 := fun h => hb (h ▸ zero_le)
        rw [←WithZero.exp_log hx,←WithZero.exp_zero] at ha
        rw [←WithZero.exp_log hx,residueThreshold,WithZero.exp_le_exp] at hb
        rw [WithZero.exp_le_exp] at ha
        rw [←WithZero.exp_log hx,show (w x).log = 0 by omega,WithZero.exp_zero]
    rw [ht]
    exact (localRing_isCompact v).isClosed.inter (localValuation_ball_open v 1 0).isClosed_compl
  have ht : hilbertShell v = ((LocalIntegers v : Set F) ×ˢ (LocalIntegers v : Set F)) ∩
      ((Prod.fst ⁻¹' {x | w x = 1}) ∪ (Prod.snd ⁻¹' {x | w x = 1})) := by
    ext x
    change w x.1 ≤ 1 ∧ w x.2 ≤ 1 ∧ _ ↔ (w x.1 ≤ 1 ∧ w x.2 ≤ 1) ∧ _
    exact and_assoc.symm
  rw [ht]
  exact ((localRing_isCompact v).prod (localRing_isCompact v)).inter_right
    ((h₁.preimage continuous_fst).union (h₁.preimage continuous_snd))

def hilbertCoordinate (x : F × F) : L := i x.1 + i x.2*r

include h in
theorem hilbert_coord_norm_ne (x : hilbertShell v) : x.val.1^2-d.val*x.val.2^2 ≠ 0 := by
  intro he
  by_cases hx : x.val.2 = 0
  · rw [hx,zero_pow (by decide),mul_zero,sub_zero,sq_eq_zero_iff] at he
    have hs := x.property.2.2
    rw [hx,he,map_zero] at hs
    exact zero_ne_one (hs.elim id id)
  · exact h (x.val.1/x.val.2) (by rw [div_pow,div_eq_iff (pow_ne_zero _ hx)]; exact sub_eq_zero.mp he)

theorem hilbert_coord_ne (x : hilbertShell v) : hilbertCoordinate v d h x.val ≠ 0 := by
  intro he
  apply hilbert_coord_norm_ne v d h x
  apply (i).injective
  rw [map_sub,map_pow,map_mul,map_pow,←quadraticRoot_sq d h,map_zero]
  unfold hilbertCoordinate at he
  linear_combination (i x.val.1 - i x.val.2*r) * he

def hilbertCoset (x : hilbertShell v) : Lˣ ⧸ (P ⊔ Subgroup.zpowers π) :=
  QuotientGroup.mk (Units.mk0 _ (hilbert_coord_ne v d h x))

theorem hilbert_coset_local : IsLocallyConstant (hilbertCoset v d h hd n hn) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let a := x.val.1
  let b := x.val.2
  let p := a^2-d.val*b^2
  let f (y : hilbertShell v) := (y.val.1*a-d.val*y.val.2*b)/p
  let g (y : hilbertShell v) := (y.val.2*a-y.val.1*b)/p
  have hp : p ≠ 0 := hilbert_coord_norm_ne v d h x
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  refine ⟨{y | w (f y-1) ≤ T n} ∩ {y | w (g y-0) ≤ T n},?_,?_,?_⟩
  · exact ((localValuation_ball_open v n 1).preimage hf).inter
      ((localValuation_ball_open v n 0).preimage hg)
  · have h₁ : f x = 1 := by
      change (a*a-d.val*b*b)/p = 1
      rw [show a*a-d.val*b*b=p by unfold p; ring,div_self hp]
    have h₂ : g x = 0 := by change (b*a-a*b)/p=0; rw [mul_comm,sub_self,zero_div]
    exact ⟨by change w (f x-1) ≤ T n; rw [h₁,sub_self,map_zero]; exact zero_le,
      by change w (g x-0) ≤ T n; rw [h₂,sub_self,map_zero]; exact zero_le⟩
  · intro y hy
    apply QuotientGroup.eq_iff_div_mem.mpr
    apply Subgroup.mem_sup_left
    refine ⟨f y,g y,hy.1,by simpa using hy.2,?_⟩
    rw [Units.val_div_eq_div_val,Units.val_mk0,Units.val_mk0,div_eq_iff (hilbert_coord_ne v d h x)]
    change hilbertCoordinate v d h y.val = (i (f y)+i (g y)*r) * (i a+i b*r)
    rw [hilbert_mul_coords v d h]
    have h₁ : f y*a+d.val*g y*b = y.val.1 := by unfold f g; field_simp; unfold p; ring
    have h₂ : f y*b+g y*a = y.val.2 := by unfold f g; field_simp; unfold p; ring
    rw [h₁,h₂]
    rfl
theorem hilbert_shell_scale (z : Lˣ) (a b : F) (hz : z.val = i a+i b*r) :
    ∃ m : ℤ, ∃ x : hilbertShell v, (π)^m * z = Units.mk0 _ (hilbert_coord_ne v d h x) := by
  let t := max (w a) (w b)
  have ht : t ≠ 0 := by
    intro he
    have h₁ := (w).map_eq_zero_iff.mp ((le_max_left (w a) (w b)).trans he.le |>.antisymm zero_le)
    have h₂ := (w).map_eq_zero_iff.mp ((le_max_right (w a) (w b)).trans he.le |>.antisymm zero_le)
    exact z.ne_zero (by rw [hz,h₁,h₂,map_zero,zero_mul,add_zero])
  let m := t.log
  let q := (finiteUnitsMap v (globalUniformizer v))^m
  have hq : w q.val * t = 1 := by
    rw [hilbert_uniformizer_value,←WithZero.exp_log ht,←WithZero.exp_add]
    exact (congrArg WithZero.exp (neg_add_cancel _)).trans WithZero.exp_zero
  have h₁ : w (q.val*a) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (le_max_left _ _)).trans_eq hq
  have h₂ : w (q.val*b) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (le_max_right _ _)).trans_eq hq
  have h₃ : w (q.val*a) = 1 ∨ w (q.val*b) = 1 := by
    rw [map_mul,map_mul]
    rcases le_total (w a) (w b) with h|h
    · exact Or.inr (by rw [←max_eq_right h]; exact hq)
    · exact Or.inl (by rw [←max_eq_left h]; exact hq)
  refine ⟨m,⟨(q.val*a,q.val*b),h₁,h₂,h₃⟩,Units.ext ?_⟩
  rw [←map_zpow,Units.val_mul,Units.val_mk0,hz]
  change i q.val * (i a+i b*r) = i (q.val*a)+i (q.val*b)*r
  rw [map_mul,map_mul]
  ring

theorem hilbert_finite_index :
    (P ⊔ Subgroup.zpowers π).index ≠ 0 := by
  let : CompactSpace (hilbertShell v) := isCompact_iff_compactSpace.mp (hilbert_shell_compact v)
  let U := P ⊔ Subgroup.zpowers π
  have hs : Function.Surjective (hilbertCoset v d h hd n hn) := by
    intro z
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U z
    obtain ⟨σ,hσ⟩ := hilbert_nontrivial_aut d h
    obtain ⟨a,b,hy,_⟩ := hilbert_coordinates d h σ hσ y.val
    obtain ⟨m,x,hx⟩ := hilbert_shell_scale v d h y a b hy
    refine ⟨x,?_⟩
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [←hx,mul_div_cancel_right]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨m,rfl⟩)
  have hf := (hilbert_coset_local v d h hd n hn).range_finite
  let : Finite (Lˣ ⧸ U) := Set.finite_univ_iff.mp (Set.range_eq_univ.mpr hs ▸ hf)
  exact Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩
end SelmerRank.HigherRecord

