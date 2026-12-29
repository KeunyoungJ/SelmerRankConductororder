import SelmerRank.ClassLocalData

set_option autoImplicit false
noncomputable section
open Filter
open scoped NumberField Classical Topology

namespace SelmerRank

variable {K : Type} [Field K] [NumberField K]

/-- Solve t+t²=a in the maximal ideal by the contraction t↦a-t².
Completeness of the actual local field gives a square root of 1+4a,
including the residue-characteristic two case. -/
theorem localSquareLift (v : FinitePrime K) (a : LocalField v)
    (ha : localValuation v a ≤ residueThreshold 1) :
    ∃ t : LocalField v, t+t^2 = a := by
  let val := localValuation v
  let z : ℕ → LocalField v := Nat.rec 0 (fun _ t => a-t^2)
  have hz0 : z 0 = 0 := rfl
  have hstep (n : ℕ) : z (n+1) = a-z n^2 := rfl
  have hz (n : ℕ) : val (z n) ≤ residueThreshold 1 := by
    induction n with
    | zero => rw [hz0,map_zero]; exact zero_le
    | succ n ih =>
      rw [hstep]
      refine (val.map_sub _ _).trans (max_le ha ?_)
      rw [map_pow]
      have hp := pow_le_pow_left₀ (show 0 ≤ val (z n) from zero_le) ih 2
      rw [residueThreshold_pow] at hp
      exact hp.trans (residueThreshold_antitone (by decide))
  have hdiff (n : ℕ) : val (z (n+1)-z n) ≤ residueThreshold (n+1) := by
    induction n with
    | zero => simpa [hstep,hz0] using ha
    | succ n ih =>
      rw [hstep (n+1),hstep n]
      rw [show (a-z (n+1)^2)-(a-z n^2) = -(z (n+1)-z n)*(z (n+1)+z n) by ring,
        map_mul,Valuation.map_neg]
      have hsum := (val.map_add _ _).trans (max_le (hz (n+1)) (hz n))
      refine (mul_le_mul ih hsum zero_le zero_le).trans_eq ?_
      rw [residueThreshold_mul]
  have htail (m n : ℕ) (hmn : m ≤ n) : val (z n-z m) ≤ residueThreshold (m+1) := by
    induction n,hmn using Nat.le_induction with
    | base => rw [sub_self,map_zero]; exact zero_le
    | succ n hmn ih =>
      rw [show z (n+1)-z m = (z (n+1)-z n)+(z n-z m) by ring]
      exact (val.map_add _ _).trans (max_le ((hdiff n).trans
        (residueThreshold_antitone (Nat.add_le_add_right hmn 1))) ih)
  have hc : CauchySeq z := by
    rw [(Valued.hasBasis_uniformity (LocalField v) (WithZero (Multiplicative ℤ))).cauchySeq_iff']
    intro γ _
    let r := MonoidWithZeroHom.ValueGroup₀.embedding (f := val.toMonoidWithZeroHom) γ.val
    have hr : r ≠ 0 := (map_ne_zero _).mpr γ.ne_zero
    obtain ⟨N,hN⟩ := exists_nat_gt (-r.log)
    refine ⟨N,?_⟩
    intro n hn
    change (Valued.v : Valuation (LocalField v) (WithZero (Multiplicative ℤ))).restrict (z N-z n) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding,show Valued.v (z N-z n) = val (z N-z n) from rfl,
      show val (z N-z n) = val (z n-z N) by rw [← Valuation.map_neg val (z n-z N),neg_sub]]
    refine (htail N n hn).trans_lt ?_
    change residueThreshold (N+1) < r
    rw [residueThreshold,← WithZero.exp_log hr,WithZero.exp_lt_exp]
    omega
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete hc
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact eventually_atTop.mpr ⟨n,fun m hm => by omega⟩
  have hlim : Tendsto (fun n => z (n+1)) atTop (𝓝 (a-t^2)) := by
    simpa only [hstep] using tendsto_const_nhds.sub (ht.pow 2)
  have he : t = a-t^2 := tendsto_nhds_unique (ht.comp hs) hlim
  exact ⟨t,by linear_combination he⟩

theorem square_of_close_one (v : FinitePrime K) (u : LocalField v)
    (hu : localValuation v (u-1) ≤ residueThreshold (2*localNatOrder v 2+1)) :
    ∃ r : LocalField v, r^2 = u := by
  have h2 := localNatOrder_val v (2:LocalIntegers v) (localNatCast_ne_zero v (by decide : (2:ℕ) ≠ 0))
  have h4 : localValuation v (4:LocalField v) = residueThreshold (2*localNatOrder v 2) := by
    rw [show (4:LocalField v) = 2^2 by norm_num,map_pow,
      show localValuation v (2:LocalField v) = _ from h2,residueThreshold_pow]
  have h4n : (4:LocalField v) ≠ 0 := fun he => localNatCast_ne_zero v (by decide : (4:ℕ) ≠ 0) (Subtype.ext he)
  let a := (u-1)/4
  have ha : localValuation v a ≤ residueThreshold 1 := by
    dsimp [a]
    rw [map_div₀,h4,div_le_iff₀ (zero_lt_iff.mpr WithZero.exp_ne_zero),residueThreshold_mul,add_comm]
    exact hu
  obtain ⟨t,ht⟩ := localSquareLift v a ha
  refine ⟨1+2*t,?_⟩
  have he : 4*(t+t^2) = u-1 := by
    rw [ht]
    dsimp [a]
    field_simp
  linear_combination he

end SelmerRank
