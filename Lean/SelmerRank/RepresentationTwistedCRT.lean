import SelmerRank.RepresentationTwistedHaar
import SelmerRank.FinitePlaceVectorApproximation

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField
open scoped Classical NumberField BigOperators

namespace SelmerRank.HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

theorem localVectorChange_apply (v : FinitePrime K) (β : LocalVectorChange v r)
    (x : Fin r→LocalField v) (i : Fin r) :
    β x i=∑ j,x j*β (Pi.single j 1) i := by
  have hx : x=∑ j : Fin r,x j • Pi.single j (1:LocalField v) := by
    rw [←Finset.univ_sum_single x]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Pi.single_smul]
    simp
  nth_rw 1 [hx]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

/-- A fixed finite-coordinate precision loss suffices for every residue
depth under the actual local continuous linear change. -/
theorem localVectorChange_precision (v : FinitePrime K) (β : LocalVectorChange v r) :
    ∃ m : ℕ,∀ n : ℕ,∀ x : Fin r→LocalField v,
      (∀ j,localValuation v (x j)≤residueThreshold (m+n)) →
      ∀ i,localValuation v (β x i)≤residueThreshold n := by
  let c : Fin r×Fin r→ℕ := fun p=>(localValuation v (β (Pi.single p.1 1) p.2)).log.toNat
  let m := ∑ p,c p
  refine ⟨m,?_⟩
  intro n x hx i
  rw [localVectorChange_apply]
  apply (localValuation v).map_sum_le
  intro j _
  have hb : localValuation v (β (Pi.single j 1) i)≤WithZero.exp (m:ℤ) := by
    apply (localValuation_le_exp_toNat_log v _).trans
    apply WithZero.exp_le_exp.mpr
    change (c (j,i):ℤ)≤(m:ℤ)
    have hc : c (j,i)≤m := Finset.single_le_sum (f:=c) (fun p _=>Nat.zero_le (c p)) (Finset.mem_univ (j,i))
    exact Int.ofNat_le.mpr hc
  rw [map_mul]
  refine (mul_le_mul' (hx j) hb).trans ?_
  rw [residueThreshold,residueThreshold,←WithZero.exp_add,WithZero.exp_le_exp,Nat.cast_add]
  omega

/-- The global lattice cut out by the actual local pullbacks of the
standard integral lattices. -/
abbrev GlobalTwistedVectors (β : ∀ v : FinitePrime K,LocalVectorChange v r) :=
  {x : Fin r→K // ∀ v i, β v (fun j=>algebraMap K (LocalField v) (x j)) i∈v.adicCompletionIntegers K}

def twistedDiagonal (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (x : GlobalTwistedVectors β) : TwistedAdelicVectors β :=
  fun v=>⟨fun j=>algebraMap K (LocalField v) (x.val j),x.property v⟩

/-- Actual simultaneous CRT on the global twisted lattice. The target
is an arbitrary point of the full product of local pullback lattices;
the global representative agrees in every prescribed transformed
residue neighborhood and is admissible at every finite place. -/
theorem twistedDiagonal_approx (β : ∀ v : FinitePrime K,LocalVectorChange v r)
    (T : Finset (FinitePrime K))
    (hβ : ∀ v∉T,∀ x : Fin r→LocalField v,β v x=x)
    (S : Finset (FinitePrime K)) (n : S→ℕ) (z : TwistedAdelicVectors β) :
    ∃ x : GlobalTwistedVectors β,∀ v : S,∀ i,
      localValuation v.val (β v.val (twistedDiagonal β x v.val).val i-β v.val (z v.val).val i)≤
        residueThreshold (n v) := by
  let U := T∪S
  let k (v : U) := if hv : v.val∈S then n ⟨v.val,hv⟩ else 0
  choose m hm using fun v : U=>localVectorChange_precision v.val (β v.val)
  obtain ⟨x,hout,hx⟩ := finitePlaceVector_approximation U r (fun v=>m v+k v) (fun v=>(z v.val).val)
  let X (v : FinitePrime K) := fun j=>algebraMap K (LocalField v) (x j)
  have hδ (v : U) (i : Fin r) : localValuation v.val
      (β v.val (X v.val) i-β v.val (z v.val).val i)≤residueThreshold (k v) := by
    have he := hm v (k v) (X v.val-(z v.val).val) (hx v) i
    rwa [map_sub,Pi.sub_apply] at he
  have hint (v : FinitePrime K) (i : Fin r) : β v (X v) i∈v.adicCompletionIntegers K := by
    change localValuation v (β v (X v) i)≤1
    by_cases hv : v∈U
    · let w : U := ⟨v,hv⟩
      have h := (localValuation v).map_add (β v (X v) i-β v (z v).val i) (β v (z v).val i)
      rw [sub_add_cancel] at h
      refine h.trans (max_le ((hδ w i).trans ?_) ((z v).property i))
      rw [residueThreshold,←WithZero.exp_zero,WithZero.exp_le_exp]
      omega
    · rw [hβ v (fun hv'=>hv (Finset.mem_union_left _ hv'))]
      exact hout v hv i
  refine ⟨⟨x,hint⟩,fun v i=>?_⟩
  let w : U := ⟨v.val,Finset.mem_union_right _ v.property⟩
  have he := hδ w i
  have hk : k w=n v := by simp [k,w,v.property]
  rw [hk] at he
  exact he

end SelmerRank.HomogeneousDiscriminant
