import SelmerRank.CubicArchDomain
import SelmerRank.FinitePlaceVectorApproximation
import SelmerRank.CubicLocalProjective

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {K : Type} [Field K] [NumberField K]

/-- A single nonzero global integer clears a finite family of finite adeles.
The exceptional primes and their exponents may depend on the family. -/
theorem finitePlace_common_denominator {ι : Type} [Finite ι] [Nonempty ι]
    (x : ∀ v : FinitePrime K, ι → LocalField v)
    (hx : ∀ᶠ v in Filter.cofinite, ∀ i, localValuation v (x v i) ≤ 1) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v i,
      localValuation v (algebraMap K (LocalField v) (d:K) * x v i) ≤ 1 := by
  choose j hj using fun v => Finite.exists_max (fun i => localValuation v (x v i))
  let n (v : FinitePrime K) : ℕ := if ∀ i, localValuation v (x v i) ≤ 1 then 0
    else (localValuation v (x v (j v))).log.toNat
  have hn : ∀ᶠ v in Filter.cofinite, n v = 0 :=
    hx.mono fun v hv => ite_eq_left hv
  have hb (v : FinitePrime K) (i : ι) : localValuation v (x v i) ≤ WithZero.exp (n v:ℤ) := by
    unfold n
    split
    · rename_i h
      simpa using h i
    · exact (hj v i).trans (localValuation_le_exp_toNat_log _ _)
  obtain ⟨d,hd,hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (idealOfOrders_nonzero n hn)
  have hdK : (d:K) ≠ 0 := by exact_mod_cast hd0
  have hdI : (d:K) ∈ (↑(idealOfOrders n) : NFFractionalIdeal K) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨d,hd,rfl⟩
  have h := ((fractionalIdeal_mem_iff_orders _ (FractionalIdeal.coeIdeal_ne_zero.mpr
    (idealOfOrders_nonzero n hn)) _).mp hdI).resolve_left hdK
  refine ⟨d,hd0,fun v i => ?_⟩
  have hle := h v
  rw [idealOfOrders_count n hn] at hle
  rw [map_mul,localValuation_algebraMap_exp v hdK]
  refine (mul_le_mul' le_rfl (hb v i)).trans ?_
  rw [← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_le_exp]
  linarith

def localEmbed (v : FinitePrime K) (f : TernaryCubic K) : TernaryCubic (LocalField v) :=
  TernaryCubic.ofCoordinates fun l => algebraMap K (LocalField v) (f.coordinates l)

def BetaIntegral (β : CubicFiniteAdeles K) (f : TernaryCubic K) : Prop :=
  ∀ v, (act (β v) (localEmbed v f)).IsLocalIntegral v

theorem localEmbed_transform (v : FinitePrime K) (A : GL (Fin 3) K) (f : TernaryCubic K) :
    localEmbed v (f.transform A.val) =
      act (rationalCubicLocalMap v (op (ProjGenLinGroup.mk A))) (localEmbed v f) := by
  rw [rationalCubicLocalMap_mk,act_mk]
  exact map_transform _ _ _

theorem localIntegral_act_iff (v : FinitePrime K) (g : LocalCubicPGL v) (hg : g ∈ localCubicU v)
    (f : TernaryCubic (LocalField v)) :
    (act g f).IsLocalIntegral v ↔ f.IsLocalIntegral v :=
  localCubicU_integral_iff v g hg f

theorem adeles_entry_denominator (g : CubicFiniteAdeles K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ (v : FinitePrime K) i j, localValuation v
      (algebraMap K (LocalField v) (d:K) *
        (act (g v) (TernaryCubic.ofCoordinates (Pi.single j 1))).coordinates i) ≤ 1 := by
  let x (v : FinitePrime K) (p : Fin 10 × Fin 10) :=
    (act (g v) (TernaryCubic.ofCoordinates (Pi.single p.2 1))).coordinates p.1
  have h : ∀ᶠ v in Filter.cofinite, ∀ p, localValuation v (x v p) ≤ 1 := by
    filter_upwards [g.eventually] with v hv
    intro p
    apply (localIntegral_act_iff v (g v) hv _).mpr _ p.1
    intro i
    rw [TernaryCubic.coordinates_ofCoordinates,Pi.single_apply]
    split <;> simp
  obtain ⟨d,hd,hd'⟩ := finitePlace_common_denominator x h
  exact ⟨d,hd,fun v i j => hd' v (i,j)⟩


theorem localEmbed_act (v : FinitePrime K) (g : (PGL(Fin 3,K))ᵐᵒᵖ) (f : TernaryCubic K) :
    localEmbed v (act g f) = act (rationalCubicLocalMap v g) (localEmbed v f) := by
  obtain ⟨A,hA⟩ := ProjGenLinGroup.mk_surjective g.unop
  rw [← show op (ProjGenLinGroup.mk A) = g from unop_injective hA,act_mk,localEmbed_transform]

theorem betaIntegral_act_iff (β : CubicFiniteAdeles K) (g : (PGL(Fin 3,K))ᵐᵒᵖ)
    (hg : g ∈ cubicBetaGroup β) (f : TernaryCubic K) :
    BetaIntegral β (act g f) ↔ BetaIntegral β f := by
  apply forall_congr'
  intro v
  have hu : β v * rationalCubicLocalMap v g * (β v)⁻¹ ∈ localCubicU v := hg v
  rw [localEmbed_act,←act_mul,← localIntegral_act_iff v _ hu (act (β v) (localEmbed v f)),
    ←act_mul,inv_mul_cancel_right]

/-- For a fixed finite twist and rational translate the support lies in a
single lattice. The denominator is independent of the height and window. -/
theorem betaIntegral_denominator (β : CubicFiniteAdeles K) (A : GL (Fin 3) K) :
    ∃ a : Kˣ, ∀ f, BetaIntegral β f → ∀ i,
      (a:K)*(f.transform A.val).coordinates i ∈ ((1 : IntegralContent K).val:NFFractionalIdeal K) := by
  let g := cubicAdelicDiagonal (op (ProjGenLinGroup.mk A)) * β⁻¹
  obtain ⟨d,hd,hg⟩ := adeles_entry_denominator g
  have hdK : (d:K) ≠ 0 := by exact_mod_cast hd
  refine ⟨Units.mk0 (d:K) hdK,fun f hf i => ?_⟩
  refine (FractionalIdeal.mem_coeIdeal _).mpr ?_
  suffices ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = (d:K)*(f.transform A.val).coordinates i by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,by change b ∈ (1 : Ideal (𝓞 K)); simp,hb⟩
  apply (integral_iff_finitePrimes_unitBall _).mpr
  intro v
  have he : localEmbed v (f.transform A.val) = act (g v) (act (β v) (localEmbed v f)) := by
    rw [←act_mul,localEmbed_transform]
    change _ = act (rationalCubicLocalMap v (op (ProjGenLinGroup.mk A)) * (β v)⁻¹ * β v) _
    rw [inv_mul_cancel_right]
  rw [map_mul]
  change localValuation v (algebraMap K (LocalField v) (d:K) *
    (fun l => algebraMap K (LocalField v) ((f.transform A.val).coordinates l)) i) ≤ 1
  rw [← TernaryCubic.coordinates_ofCoordinates (fun l =>
    algebraMap K (LocalField v) ((f.transform A.val).coordinates l))]
  change localValuation v (algebraMap K (LocalField v) (d:K) *
    (localEmbed v (f.transform A.val)).coordinates i) ≤ 1
  rw [he,act_expansion,Finset.mul_sum]
  apply (localValuation v).map_sum_le
  intro j _
  rw [←mul_assoc,map_mul]
  exact (mul_le_of_le_one_left zero_le (hg v i j)).trans (hf v j)

end SelmerRank.CubicSiegel

