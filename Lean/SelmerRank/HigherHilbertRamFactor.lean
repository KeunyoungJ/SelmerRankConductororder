import SelmerRank.HigherHilbertRamOrder
import SelmerRank.HigherHilbertTraceAction
import SelmerRank.CubicFixedDivisor

/-! Local quotient data attached to a ramified prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

open CubicDivisor CubicIdealSeries
local notation "R" => ramified K L

structure QuadraticPlace (w : R) where
  group : Type
  [inst : CommGroup group]
  order : group →* Multiplicative ℤ
  action : group →* group
  diag : Lˣ →* group
  base : (LocalField (underPrime K w.val))ˣ →* group
  finite : Finite order.ker
  order_fixed : order.comp action = order
  action_twice : Function.Involutive action
  exactness : (quadraticProduct action).ker = (quadraticDifference action).range
  fixed : (quadraticDifference action).ker = base.range
  norm : ∀ x, base x ∈ (quadraticProduct action).range ↔
    x ∈ quadraticNorms (finiteUnitsMap (underPrime K w.val) d)
  order_diag : ∀ x, ordPrime L w.val x = (order (diag x)).toAdd
  action_diag : ∀ x, diag (Units.map σ.toRingEquiv.toMonoidHom x) = action (diag x)
  base_diag : ∀ x : Kˣ, diag (Units.map (i).toMonoidHom x) =
    base (finiteUnitsMap (underPrime K w.val) x)
  congruence : ∀ x : (LocalField (underPrime K w.val))ˣ,
    localValuation (underPrime K w.val) (x.val-1) ≤
      residueThreshold (3*localNatOrder (underPrime K w.val) (2:LocalIntegers (underPrime K w.val))+1) →
      base x = 1

attribute [instance] QuadraticPlace.inst

include hσ in
theorem quadratic_place_exists (w : R)
    (hd : localValuation (underPrime K w.val) (finiteUnitsMap (underPrime K w.val) d).val ≤ 1) :
    Nonempty (QuadraticPlace d h σ w) := by
  let v := underPrime K w.val
  let j := algebraMap K (LocalField v)
  let b := Units.map j.toMonoidHom d
  let hy : ∀ x : LocalField v, x^2 ≠ b.val := quadratic_ramified_nonsplit d h σ hσ w
  have hb : localValuation v b.val ≤ 1 := hd
  obtain ⟨ρ,hρ⟩ := hilbert_nontrivial_aut b hy
  let e := localNatOrder v (2:LocalIntegers v)
  let n := 2*e+1
  have hn : e < n := by unfold n; omega
  have h₁ : 2*e ≤ n := Nat.le_succ _
  let U := hilbertTrace v b hy hb n hn
  let q := QuotientGroup.mk' U
  let E := QuadraticField b hy
  let g := quadraticUnitLift d h j hy
  let u := Units.map (algebraMap (LocalField v) E).toMonoidHom
  let t := traceAction v b hy ρ hρ hb n hn h₁
  refine ⟨{ group := Eˣ ⧸ U
            order := traceOrder v b hy ρ hρ hb n hn
            action := t
            diag := q.comp g
            base := q.comp u
            finite := trace_zero_finite v b hy ρ hρ hb n hn
            order_fixed := trace_order_action v b hy ρ hρ hb n hn h₁
            action_twice := trace_action_twice v b hy ρ hρ hb n hn h₁
            exactness := ?_
            fixed := ?_
            norm := ?_
            order_diag := ?_
            action_diag := ?_
            base_diag := ?_
            congruence := ?_ }⟩
  · unfold t
    rw [trace_action_product,trace_action_difference]
    exact trace_quotient_exact v b hy ρ hρ hb n hn h₁
  · unfold t
    rw [trace_action_difference]
    exact trace_quotient_fixed v b hy ρ hρ hb n hn h₁
  · intro x
    unfold t
    rw [trace_action_product]
    exact trace_quotient_norm_iff v b hy ρ hρ hb n hn x
  · intro x
    change ordPrime L w.val x = (localOrder v (quadraticNormValue b hy ρ hρ (g x))).toAdd
    rw [quadratic_ramified_order d h σ hσ w]
    unfold g
    rw [quadratic_lift_norm d h j hy σ hσ ρ hρ]
    exact (local_order_global v _).symm
  · intro x
    change q (g _) = t (q (g x))
    unfold t
    rw [trace_action_apply]
    exact congrArg q (Units.ext (quadratic_lift_action d h j hy σ hσ ρ hρ x.val))
  · intro x
    exact congrArg q (Units.ext (quadratic_lift_base d h j hy x.val))
  · intro x hx
    change q (u x) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    have ht : localValuation v (x.val-1) ≤ residueThreshold (n+e) := by
      rw [show n+e = 3*e+1 by unfold n; omega]
      exact hx
    exact ⟨x.val,0,ht.trans (residueThreshold_antitone (by omega)),
      by rw [map_zero]; exact zero_le,by rw [sub_zero]; exact ht,by rw [map_zero,zero_mul,add_zero]; rfl⟩

end SelmerRank.HigherRecord

