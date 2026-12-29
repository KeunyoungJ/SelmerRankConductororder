import SelmerRank.CosetOrbitMultiplicity
import SelmerRank.RepresentationCosetProductBound

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- A uniform bound on the number of integral arrival orbits and on
the rational stabilizer suffices for the smooth local coset factors.
The bad tuple bound retains the full valuation weight. -/
theorem integralOrbit_count_of_localSmoothOrbits (M N C : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ A : ℝ,0<A ∧
      ∀ {G X : Type} [Group G] [MulAction G X]
        {L Y : FinitePrime K→Type} [∀ v,Group (L v)] [∀ v,MulAction (L v) (Y v)]
        (φ : ∀ v,G→*L v) (U : ∀ v,Subgroup (L v)) (Γ : Subgroup G)
        (_hΓ : ∀ g : G,(∀ v,φ v g∈U v)→g∈Γ)
        (f : X) (P : X→Prop) (fLocal : ∀ v,Y v)
        (B T : Finset (FinitePrime K)) (_hBT : Disjoint B T)
        (S : ∀ v,Set (Quotient (QuotientGroup.rightRel (U v))))
        (_hS : ∀ q v,integralOrbitCoset φ U Γ f P q v∈S v)
        (_hfinite : ∀ v∈B∪T,Finite (S v))
        (_houtside : ∀ v∉B∪T,(S v).Subsingleton)
        (L₀ Z : ℝ),
      0≤L₀→primeSetNorm T≤Z→
      (Nat.card (∀ v : B,S v.val):ℝ)≤L₀^C→
      (∀ v∈T,Finite (MulAction.stabilizer (L v) (fLocal v)))→
      (∀ v∈T,Nat.card (MulAction.stabilizer (L v) (fLocal v))≤M)→
      (∀ v∈T,Nat.card (Set.range (fun q : S v=>rightCosetOrbit (U v) (fLocal v) q.val))≤N)→
      Finite (IntegralOrbitQuotient Γ f P) ∧
        (Nat.card (IntegralOrbitQuotient Γ f P):ℝ)≤A*L₀^C*Z^ε := by
  obtain ⟨A,hA,h⟩ := representationCosetProduct_bound (K:=K) (M*N) C ε he
  refine ⟨A,hA,?_⟩
  intro G X _ _ L Y _ _ φ U Γ hΓ f P fLocal B T hBT S hS hfinite houtside L₀ Z hL hZ hBad hfin hstab hOrbit
  have hSm (v : FinitePrime K) (hv : v∈T) : Nat.card (S v)≤M*N := by
    let := hfin v hv
    let := hfinite v (Finset.mem_union_right _ hv)
    let F := (Set.toFinite (S v)).toFinset
    have hc : F.card=Nat.card (S v) := by
      rw [Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card (S v) (Set.toFinite (S v))]
    have hImg : (F.image (rightCosetOrbit (U v) (fLocal v))).card≤N := by
      let R := Set.range (fun q : S v=>rightCosetOrbit (U v) (fLocal v) q.val)
      have hset : (↑(F.image (rightCosetOrbit (U v) (fLocal v))) : Set _) = R := by
        ext q
        simp [F,R]
      rw [←Set.ncard_coe_finset,hset,←Nat.card_coe_set_eq]
      exact hOrbit v hv
    rw [←hc]
    exact (rightCosetOrbit_count (U v) (fLocal v) F).trans (Nat.mul_le_mul (hstab v hv) hImg)
  obtain ⟨hprod, hbound⟩ := h B T hBT (fun v=>S v) L₀ Z hL hZ hfinite hBad hSm
  obtain ⟨hfinQ,hcardQ⟩ := integralOrbit_count_le φ U Γ hΓ f P (B∪T) S hS
    (fun v=>hfinite v.val v.property) houtside
  rw [Nat.card_pi] at hbound
  exact ⟨hfinQ,(by exact_mod_cast hcardQ : (Nat.card (IntegralOrbitQuotient Γ f P):ℝ)≤
    (↑(∏ v : ↥(B∪T),Nat.card (S v.val)):ℝ)).trans hbound⟩

end SelmerRank
