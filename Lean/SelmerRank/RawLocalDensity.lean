import SelmerRank.LocalRecord
import SelmerRank.LocalIdealSeries

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Classical NumberField Topology ENNReal

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quadraticFiber_uniform_mass (v : FinitePrime K) (m t : ℕ)
    (a c : LocalIntegers v) (hc : localValuation v (c:LocalField v) = residueThreshold t)
    (S : Set (LocalIntegers v))
    (hS : ∀ b ∈ S, localValuation v ((a:LocalField v)+c*(b:LocalField v)^2) ≤ residueThreshold m) :
    (localHaar v).real S ≤ 2 / primeNorm v^((m-t+1)/2) := by
  let n := (m-t+1)/2
  by_cases hne : S.Nonempty
  · obtain ⟨b₀,hb₀⟩ := hne
    have hsub : S ⊆ {b | localValuation v ((b:LocalField v)-b₀) ≤ residueThreshold n} ∪
        {b | localValuation v ((b:LocalField v)-(-b₀:LocalIntegers v)) ≤ residueThreshold n} := by
      intro b hb
      change localValuation v ((b:LocalField v)-b₀) ≤ residueThreshold n ∨
        localValuation v ((b:LocalField v)- -(b₀:LocalField v)) ≤ residueThreshold n
      rw [sub_neg_eq_add]
      by_contra! h
      have hprod : residueThreshold t*localValuation v ((b:LocalField v)-b₀)*
          localValuation v ((b:LocalField v)+b₀) ≤ residueThreshold m := by
        rw [← hc,← map_mul,← map_mul,
          show (c:LocalField v)*((b:LocalField v)-b₀)*((b:LocalField v)+b₀) =
            ((a:LocalField v)+c*(b:LocalField v)^2)-((a:LocalField v)+c*(b₀:LocalField v)^2) by ring]
        exact ((localValuation v).map_sub _ _).trans (max_le (hS b hb) (hS b₀ hb₀))
      have hn : n ≠ 0 := by
        intro hn
        have := (localValuation v).map_sub (b:LocalField v) (b₀:LocalField v)
        rw [hn,residueThreshold,Int.natCast_zero,neg_zero,WithZero.exp_zero] at h
        exact h.1.not_ge (this.trans (max_le b.property b₀.property))
      have h₁ (x : WithZero (Multiplicative ℤ)) (hx : residueThreshold n < x) :
          residueThreshold (n-1) ≤ x := by
        have hn0 : x ≠ 0 := (zero_le.trans_lt hx).ne'
        rw [← WithZero.exp_log hn0] at hx ⊢
        rw [residueThreshold,WithZero.exp_lt_exp] at hx
        rw [residueThreshold,WithZero.exp_le_exp]
        omega
      have hm : residueThreshold m < residueThreshold (t+(n-1)+(n-1)) := by
        rw [residueThreshold,residueThreshold,WithZero.exp_lt_exp]
        dsimp [n] at *
        omega
      rw [← residueThreshold_mul,← residueThreshold_mul] at hm
      exact hm.not_ge ((mul_le_mul (mul_le_mul le_rfl (h₁ _ h.1) zero_le zero_le) (h₁ _ h.2) zero_le zero_le).trans hprod)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [localResidueBall_mass,localResidueBall_mass]
    ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
    exact div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _)

def rawDiscTail (v : FinitePrime K) (j : ℕ) : Set (LocalIntegers v × LocalIntegers v) :=
  {p | localDiscriminant v p ∈ localResidueIdeal v j}

def rawDiscMass (v : FinitePrime K) (j : ℕ) : ℝ :=
  (localPairHaar v).real (rawDiscTail v j \ rawDiscTail v (j+1))

theorem rawDiscTail_measurable (v : FinitePrime K) (j : ℕ) :
    MeasurableSet (rawDiscTail v j) :=
  (localResidueIdeal_open v j).measurableSet.preimage (localDiscriminant_continuous v).measurable

theorem rawDiscMass_nonneg (v : FinitePrime K) (j : ℕ) : 0 ≤ rawDiscMass v j :=
  measureReal_nonneg

theorem rawDiscTail_deep_mass (v : FinitePrime K) (j : ℕ) :
    (localPairHaar v).real (rawDiscTail v j) ≤
      2/primeNorm v^((j-localNatOrder v 16-localNatOrder v 27+1)/2) := by
  have hc := localNatOrder_val v (27:LocalIntegers v) (localNatCast_ne_zero v (by decide : (27:ℕ) ≠ 0))
  have hh := localVerticalMass_le v (rawDiscTail_measurable v j) MeasurableSet.univ
    (2/primeNorm v^((j-localNatOrder v 16-localNatOrder v 27+1)/2)) (div_nonneg (by norm_num) (pow_nonneg (primeNorm_pos v).le _))
    (fun _ _ => mem_univ _) (fun a _ => by
      apply quadraticFiber_uniform_mass v (j-localNatOrder v 16) (localNatOrder v 27) (4*a^3) 27 hc
      intro b hb
      exact localDiscriminant_depth v (a,b) j hb)
  rwa [probReal_univ,one_mul] at hh

theorem rawDiscTail_tame_mass (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) (hj : 2 ≤ j) :
    (localPairHaar v).real (rawDiscTail v j) ≤ 3/primeNorm v^2 := by
  have h16 : localNatOrder v (16:LocalIntegers v) = 0 := by
    apply residueThreshold_injective
    rw [← localNatOrder_val v (16:LocalIntegers v) (by simpa using localNatCast_ne_zero v (by decide : (16:ℕ) ≠ 0)),residueThreshold]
    obtain ⟨h₂,_,_⟩ := localTame_constants v hv
    change localValuation v (16:LocalField v) = _
    rw [show (16:LocalField v) = 2^4 by norm_num,map_pow,h₂,one_pow]
    rfl
  have hsub : rawDiscTail v j ⊆ tameUnitTail v 1 ∪
      ((localResidueIdeal v 1 : Set (LocalIntegers v)) ×ˢ (localResidueIdeal v 1 : Set (LocalIntegers v))) := by
    intro p hp
    have hh := localDiscriminant_depth v p j hp
    rw [h16,Nat.sub_zero] at hh
    by_cases hA : p.1 ∈ localResidueIdeal v 1
    · exact Or.inr ⟨hA,localForm_tame_depth_nonunit v hv p hA (localResidueIdeal_mono v (by omega) hh)⟩
    · left
      have hA' := (localResidueIdeal_iff v 1 p.1).not.mp hA
      simp only [not_or,not_le] at hA'
      exact ⟨(localOrderLevel_mem v 0 p.1).mpr ⟨hA'.1,by omega⟩,localResidueIdeal_mono v hj hh⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [localRectangle_mass]
  exact (add_le_add (tameUnitTail_mass v hv 1) le_rfl).trans_eq (by ring)

theorem rawDiscMass_le_tail (v : FinitePrime K) (j : ℕ) :
    rawDiscMass v j ≤ (localPairHaar v).real (rawDiscTail v j) :=
  measureReal_mono sdiff_subset

theorem rawDiscTail_tame_deep_mass (v : FinitePrime K) (hv : (6:𝓞 K) ∉ v.asIdeal) (j : ℕ) :
    (localPairHaar v).real (rawDiscTail v j) ≤ 2/primeNorm v^((j+1)/2) := by
  obtain ⟨h₂,_,h27⟩ := localTame_constants v hv
  have h16 : localNatOrder v (16:LocalIntegers v) = 0 := by
    apply residueThreshold_injective
    rw [← localNatOrder_val v (16:LocalIntegers v) (by simpa using localNatCast_ne_zero v (by decide : (16:ℕ) ≠ 0)),residueThreshold]
    change localValuation v (16:LocalField v) = _
    rw [show (16:LocalField v) = 2^4 by norm_num,map_pow,h₂,one_pow]
    rfl
  have h27' : localNatOrder v (27:LocalIntegers v) = 0 := by
    apply residueThreshold_injective
    rw [← localNatOrder_val v (27:LocalIntegers v) (by simpa using localNatCast_ne_zero v (by decide : (27:ℕ) ≠ 0)),residueThreshold]
    exact h27
  simpa only [h16,h27',Nat.sub_zero] using rawDiscTail_deep_mass v j

end SelmerRank
