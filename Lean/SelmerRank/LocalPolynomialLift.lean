import SelmerRank.RegularPolynomialLocal
import SelmerRank.LocalDensityBounds
import SelmerRank.TameResidueField
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open MvPolynomial Matrix Set
open scoped Classical NumberField Topology

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem localResidueIdeal_antitone' (v : FinitePrime K) {m n : ℕ} (h : m≤n) :
    localResidueIdeal v n≤localResidueIdeal v m :=
  fun _ hx=>hx.trans (residueThreshold_antitone h)

theorem localResidueIdeal_sq_le (v : FinitePrime K) (n : ℕ) :
    (localResidueIdeal v n)^2≤localResidueIdeal v (n+n) := by
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change localValuation v ((x:LocalField v)*(y:LocalField v))≤residueThreshold (n+n)
  rw [map_mul,←residueThreshold_mul]
  exact mul_le_mul hx hy zero_le zero_le

theorem localResidueIdeal_separated (v : FinitePrime K) (x : LocalIntegers v)
    (h : ∀ n : ℕ,x∈localResidueIdeal v (n+1)) : x=0 := by
  by_contra hn
  have hx := h (localNatOrder v x)
  change localValuation v (x:LocalField v)≤residueThreshold (localNatOrder v x+1) at hx
  rw [localNatOrder_val v x hn,residueThreshold,residueThreshold,WithZero.exp_le_exp] at hx
  omega

/-- Multivariate lifting in the actual compact local integer ring.
The invertible reduced Jacobian gives corrections of increasing
precision. A nested intersection gives an exact solution having the
prescribed residue. -/
theorem regularPolynomial_local_lift (v : FinitePrime K) {n : ℕ}
    (p : Fin n→MvPolynomial (Fin n) (LocalIntegers v)) (a y : Fin n→LocalIntegers v)
    (herr : ∀ i,y i-eval a (p i)∈localResidueIdeal v 1)
    (hjac : (Matrix.of fun i j=>eval (IsLocalRing.residue (LocalIntegers v) ∘ a)
      (pderiv j (MvPolynomial.map (IsLocalRing.residue (LocalIntegers v)) (p i)))).det≠0) :
    ∃ b : Fin n→LocalIntegers v,
      (∀ i,b i-a i∈localResidueIdeal v 1) ∧ (∀ i,eval b (p i)=y i) := by
  let A := LocalIntegers v
  let S (m : ℕ) : Set (Fin n→A) := {b | (∀ i,b i-a i∈localResidueIdeal v 1) ∧
    ∀ i,y i-eval b (p i)∈localResidueIdeal v (m+1)}
  have hmono (m : ℕ) : S (m+1)⊆S m := fun b hb=>⟨hb.1,fun i=>
    localResidueIdeal_antitone' v (by omega) (hb.2 i)⟩
  have hclosed (m : ℕ) : IsClosed (S m) := by
    change IsClosed ({b | ∀ i,b i-a i∈localResidueIdeal v 1} ∩
      {b | ∀ i,y i-eval b (p i)∈localResidueIdeal v (m+1)})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i=>(localResidueIdeal_closed v 1).preimage
        (show Continuous (fun b : Fin n→A=>b i-a i) from (continuous_apply i).sub continuous_const)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i=>(localResidueIdeal_closed v (m+1)).preimage
        (show Continuous (fun b : Fin n→A=>y i-eval b (p i)) from
          continuous_const.sub (MvPolynomial.continuous_eval (p i)))
  have hn (m : ℕ) : (S m).Nonempty := by
    induction m with
    | zero => exact ⟨a,fun i=>by simp,herr⟩
    | succ m ih =>
      obtain ⟨b,hb⟩ := ih
      have hr : IsLocalRing.residue A ∘ b=IsLocalRing.residue A ∘ a := by
        funext i
        have h := hb.1 i
        rw [localResidueIdeal_one,←IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at h
        exact h
      have hj : (Matrix.of fun i j=>eval (IsLocalRing.residue A ∘ b)
        (pderiv j (MvPolynomial.map (IsLocalRing.residue A) (p i)))).det≠0 := by
        rw [hr]
        exact hjac
      obtain ⟨c,hc,he⟩ := regularPolynomial_newton_step (localResidueIdeal v (m+1)) p b y hb.2 hj
      refine ⟨c,?_,?_⟩
      · intro i
        have h := localResidueIdeal_antitone' v (show 1≤m+1 by omega) (hc i)
        have hh := Ideal.add_mem (localResidueIdeal v 1) h (hb.1 i)
        convert hh using 1
        ring
      · intro i
        exact localResidueIdeal_antitone' v (show m+1+1≤(m+1)+(m+1) by omega)
          (localResidueIdeal_sq_le v (m+1) (he i))
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hmono hn
    (hclosed 0).isCompact hclosed
  rw [Set.mem_iInter] at hb
  refine ⟨b,(hb 0).1,fun i=>?_⟩
  exact (sub_eq_zero.mp (localResidueIdeal_separated v _ (fun m=>(hb m).2 i))).symm

end SelmerRank
