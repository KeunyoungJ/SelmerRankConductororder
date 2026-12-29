import SelmerRank.QuarticGlobalSplitting
import SelmerRank.ContentShellTransfer

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite
open scoped Classical MatrixGroups

namespace SelmerRank.QuarticDescent
variable {K : Type} [Field K] [NumberField K] (p : Pair K)
local notation "F" => Fiber p

theorem exact_orbits (hm : HasseMinkowskiTernaryInput K) :
    Nonempty (SolubleOrbits p ≃ {a : SelmerClasses (shortCurve p) 2 // a ≠ 0}) := by
  have hl := QuarticComparison.localComparison p
  have hg := selmerSplit_of_hasseMinkowski p hm
  let emb := embedding p Eligible
  have good (x : SolubleOrbits p) : emb x ∈ selmerSubgroup (shortCurve p) 2 ∧ emb x ≠ 0 := by
    refine Quotient.inductionOn x ?_
    intro f
    exact ⟨(hl f.val).mp f.property.1,mt (class_zero_iff p f.val).mp f.property.2⟩
  let m : SolubleOrbits p → {a : SelmerClasses (shortCurve p) 2 // a ≠ 0} :=
    fun x => ⟨⟨emb x,(good x).1⟩,fun h => (good x).2 (congrArg Subtype.val h)⟩
  refine ⟨Equiv.ofBijective m ⟨fun x y h => emb.injective (congrArg
    (fun t : {a : SelmerClasses (shortCurve p) 2 // a ≠ 0} => t.val.val) h),?_⟩⟩
  intro a
  let c := a.val.val.out
  have hc : cocycleClass c = a.val.val := Quotient.out_eq _
  have hmem : a.val.val ∈ selmerSubgroup (shortCurve p) 2 := a.val.property
  obtain ⟨f,hf⟩ := (image_iff_split p c).mpr (hg c (hc.symm ▸ hmem))
  have he : orbitClass p f = a.val.val := hf.trans hc
  have hx : Eligible f.val := by
    refine ⟨(hl f).mpr (he.symm ▸ hmem),fun hr => a.property (Subtype.ext ?_)⟩
    exact he.symm.trans ((class_zero_iff p f).mpr hr)
  exact ⟨Quotient.mk _ ⟨f,hx⟩,Subtype.ext (Subtype.ext he)⟩


theorem orbitCount_eq (hm : HasseMinkowskiTernaryInput K)
    [Finite (SelmerClasses (shortCurve (pairClass p).out) 2)] :
    Finite (SolubleOrbits p) ∧
      (Nat.card (SolubleOrbits p) : ℝ) = classExactOrderCount 2 (pairClass p) := by
  have hcard := selmer_card_pairClass p 2
  have : Finite (SelmerClasses (shortCurve p) 2) :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne Nat.card_pos.ne')
  obtain ⟨b⟩ := exact_orbits p hm
  refine ⟨Finite.of_injective _ b.injective,?_⟩
  have h (a : SelmerClasses (shortCurve p) 2) : a ≠ 0 ↔ addOrderOf a = 2 := by
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (selmer_level_kills a)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
    · have hz : a = 0 := by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq h))
      simp [hz]
    · exact ⟨fun _ => h,fun h0 he => by simp [he] at h0⟩
  have hu : Nat.card (SolubleOrbits p) = exactOrderCount (shortCurve p) 2 :=
    Nat.card_congr (b.trans (Equiv.subtypeEquiv (Equiv.refl _) h))
  rw [hu,classExactOrderCount]
  congr 1
  apply Nat.add_right_cancel (m:=1)
  rw [exactOrderCount_prime _ Nat.prime_two,exactOrderCount_prime _ Nat.prime_two,hcard]

open NumberField ContentShell
open scoped NumberField
variable (hC : LocalConductorInput K)

def orbitShell (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (X Z : ℝ) : ℝ :=
  let A := fun t => ∑ q ∈ exactRawSample hC (chosenContent c) X t,
    if rationalTorsionException 2 (pairClass q) then 0
    else U X (pairClass q) * (Nat.card (SolubleOrbits q) : ℝ)
  A (2*Z) - A Z

theorem orbitShell_eq (hm : HasseMinkowskiTernaryInput K)
    (hfin : ∀ E : IsoClass K, Finite (SelmerClasses (shortCurve E.out) 2))
    (U : ℝ → IsoClass K → ℝ) (c : ClassGroup (𝓞 K)) (X Z : ℝ) :
    orbitShell hC U c X Z = contentShell hC 2 U c X Z := by
  have he (t : ℝ) :
      (∑ q ∈ exactRawSample hC (chosenContent c) X t,
        if rationalTorsionException 2 (pairClass q) then 0
        else U X (pairClass q) * (Nat.card (SolubleOrbits q) : ℝ)) =
      ∑ q ∈ exactRawSample hC (chosenContent c) X t, exactWeight 2 U X (pairClass q) := by
    apply Finset.sum_congr rfl
    intro q hq
    unfold exactWeight
    by_cases hx : rationalTorsionException 2 (pairClass q)
    · simp [hx]
    have := hfin (pairClass q)
    rw [(orbitCount_eq q hm).2]
  exact congrArg₂ (· - ·) (he (2*Z)) (he Z)

end SelmerRank.QuarticDescent
