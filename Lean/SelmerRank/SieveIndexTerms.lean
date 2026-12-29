import SelmerRank.SieveHaarCutoff
import SelmerRank.RawPairSieve

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def sieveIndexPositive (a : LocalExponentList K) : Finset (FinitePrime K) :=
  a.1.filter (fun v => 0 < signedPositiveOrder a v)

def sieveIndexNegative (a : LocalExponentList K) : Finset (FinitePrime K) :=
  a.1.filter (fun v => signedPositiveOrder a v = 0)

theorem sieveIndex_union (a : LocalExponentList K) :
    sieveIndexPositive a ∪ sieveIndexNegative a = a.1 := by
  ext v
  simp only [sieveIndexPositive,sieveIndexNegative,Finset.mem_union,Finset.mem_filter]
  by_cases h : signedPositiveOrder a v = 0
  · simp [h]
  · simp [h,Nat.pos_of_ne_zero h]

theorem sieveIndex_disjoint (a : LocalExponentList K) :
    Disjoint (sieveIndexPositive a) (sieveIndexNegative a) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  have h := (Finset.mem_filter.mp hv).2
  rw [(Finset.mem_filter.mp hw).2] at h
  omega

def sieveIndexOf (f : FinitePrime K → ℕ) (I J : Finset (FinitePrime K)) : LocalExponentList K :=
  ⟨I ∪ J,fun v => if v.val ∈ I then f v.val else 0⟩

theorem sieveIndexOf_positive (f : FinitePrime K → ℕ) (I J : Finset (FinitePrime K))
    (hf : ∀ v ∈ I, 0 < f v) :
    sieveIndexPositive (sieveIndexOf f I J) = I := by
  ext v
  by_cases hv : v ∈ I
  · simp [sieveIndexPositive,sieveIndexOf,signedPositiveOrder,hv,hf v hv]
  · simp [sieveIndexPositive,sieveIndexOf,signedPositiveOrder,hv]

theorem sieveIndexOf_negative (f : FinitePrime K → ℕ) (I J : Finset (FinitePrime K))
    (hf : ∀ v ∈ I, 0 < f v) (hIJ : Disjoint I J) :
    sieveIndexNegative (sieveIndexOf f I J) = J := by
  ext v
  by_cases hv : v ∈ I
  · have hJ := Finset.disjoint_left.mp hIJ hv
    simp [sieveIndexNegative,sieveIndexOf,signedPositiveOrder,hv,(hf v hv).ne',hJ]
  · simp [sieveIndexNegative,sieveIndexOf,signedPositiveOrder,hv]

def sieveIndexCompatible (hC : LocalConductorInput K) (E : IsoClass K) (c : IntegralContent K)
    (a : LocalExponentList K) : Prop :=
  ∀ v : a.1, if a.2 v = 0 then v.val ∈ sieveBad hC E c
    else v.val ∈ sievePositive hC E c ∧ quotientExponent hC E v.val = a.2 v

theorem sieveIndexCompatible_local (hC : LocalConductorInput K) (a c : IntegralContent K)
    (p : Pair K) (h : contentIdeal p = (a.val:NFFractionalIdeal K)*(c.val:NFFractionalIdeal K))
    (i : LocalExponentList K) :
    sieveIndexCompatible hC (pairClass p) c i ↔
      ∀ v : i.1, if i.2 v = 0 then prescribedLocalPair a c p v.val h ∉ localQuotientStratum hC v.val 0
        else prescribedLocalPair a c p v.val h ∈ localQuotientStratum hC v.val (i.2 v) := by
  unfold sieveIndexCompatible
  apply forall_congr'
  intro v
  by_cases hv : i.2 v = 0
  · simp [hv,sieveBad_actual hC a c p v.val h]
  · simp [hv,mem_sievePositive,prescribedLocalPair_stratum]
    intro he _ hz
    exact hv (he.symm.trans hz)

theorem sieveIndex_ext (a b : LocalExponentList K) (hS : a.1 = b.1)
    (h : ∀ (v : a.1) (w : b.1), v.val = w.val → a.2 v = b.2 w) : a = b := by
  rcases a with ⟨S,f⟩
  rcases b with ⟨T,g⟩
  dsimp at hS
  subst T
  congr 1
  funext v
  exact h v v rfl

theorem sieveIndexCompatible_spec (hC : LocalConductorInput K) (E : IsoClass K)
    (c : IntegralContent K) (a : LocalExponentList K) (h : sieveIndexCompatible hC E c a) :
    sieveIndexPositive a ⊆ sievePositive hC E c ∧
      sieveIndexNegative a ⊆ sieveBad hC E c \ sieveIndexPositive a ∧
      a = sieveIndexOf (quotientExponent hC E) (sieveIndexPositive a) (sieveIndexNegative a) := by
  have hp : ∀ v : a.1, v.val ∈ sieveIndexPositive a ↔ 0 < a.2 v := by
    intro v
    change v.val ∈ a.1.filter (fun w => 0 < signedPositiveOrder a w) ↔ _
    rw [Finset.mem_filter]
    change (_ ∧ 0 < (if h : v.val ∈ a.1 then a.2 ⟨v.val,h⟩ else 0)) ↔ _
    rw [dite_eq_left v.property]
    exact ⟨fun h => h.2,fun h => ⟨v.property,h⟩⟩
  have hn : ∀ v : a.1, v.val ∈ sieveIndexNegative a ↔ a.2 v = 0 := by
    intro v
    simp [sieveIndexNegative,signedPositiveOrder,v.property]
  refine ⟨?_,?_,?_⟩
  · intro v hv
    let w : a.1 := ⟨v,(Finset.mem_filter.mp hv).1⟩
    have hw := (hp w).mp hv
    have hh := h w
    rw [ite_eq_right hw.ne'] at hh
    exact hh.1
  · intro v hv
    let w : a.1 := ⟨v,(Finset.mem_filter.mp hv).1⟩
    have hw := (hn w).mp hv
    have hh := h w
    rw [ite_eq_left hw] at hh
    exact Finset.mem_sdiff.mpr ⟨hh,fun hh' => (Finset.disjoint_left.mp (sieveIndex_disjoint a) hh') hv⟩
  · have he := sieveIndex_union a
    apply sieveIndex_ext _ _ he.symm
    intro v w hv
    change a.2 v = if w.val ∈ sieveIndexPositive a then quotientExponent hC E w.val else 0
    rw [← hv]
    by_cases hzero : a.2 v = 0
    · rw [ite_eq_right (fun h' => by have := (hp v).mp h'; omega),hzero]
    · rw [ite_eq_left ((hp v).mpr (Nat.pos_of_ne_zero hzero))]
      have hh := h v
      rw [ite_eq_right hzero] at hh
      exact hh.2.symm

theorem sieveIndexOf_compatible (hC : LocalConductorInput K) (E : IsoClass K)
    (c : IntegralContent K) (I J : Finset (FinitePrime K))
    (hi : I ⊆ sievePositive hC E c) (hj : J ⊆ sieveBad hC E c \ I) :
    sieveIndexCompatible hC E c (sieveIndexOf (quotientExponent hC E) I J) := by
  intro v
  by_cases hv : v.val ∈ I
  · have hk := (mem_sievePositive hC E c v.val).mp (hi hv)
    have he : (sieveIndexOf (quotientExponent hC E) I J).2 v = quotientExponent hC E v.val := by
      change (if v.val ∈ I then quotientExponent hC E v.val else 0) = _
      rw [ite_eq_left hv]
    rw [he,ite_eq_right hk.2]
    exact ⟨hi hv,rfl⟩
  · have hJ : v.val ∈ J := (Finset.mem_union.mp v.property).resolve_left hv
    simp [sieveIndexOf,hv,(Finset.mem_sdiff.mp (hj hJ)).1]

theorem sieveIndexOf_norm (f : FinitePrime K → ℕ) (I J : Finset (FinitePrime K))
    (hf : ∀ v ∈ I, 0 < f v) (hd : Disjoint I J) :
    signedSieveNorm (sieveIndexOf f I J) = (∏ v ∈ I, primeNorm v^f v)*primeSetNorm J := by
  unfold signedSieveNorm sieveIndexOf primeSetNorm
  change (∏ v ∈ (I ∪ J).attach, primeNorm v.val^signedLocalExponent (if v.val ∈ I then f v.val else 0)) = _
  rw [Finset.prod_attach (I ∪ J) (fun v => primeNorm v^signedLocalExponent (if v ∈ I then f v else 0))]
  change (∏ v ∈ I ∪ J, primeNorm v^signedLocalExponent (if v ∈ I then f v else 0)) = _
  rw [Finset.prod_union hd]
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [hv,signedLocalExponent,Nat.succ_le_of_lt (hf v hv)]
  · apply Finset.prod_congr rfl
    intro v hv
    have hn : v ∉ I := fun h => Finset.disjoint_left.mp hd h hv
    simp [signedLocalExponent,hn]

end SelmerRank
