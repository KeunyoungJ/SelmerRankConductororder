import SelmerRank.RawOddTorsionCount

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def classOddRoot (m : ℕ) (E : IsoClass K) : Prop :=
  ∃ x : K, oddTorsionForm m E.out.val.1 E.out.val.2 x=0

omit [NumberField K] in
theorem oddRoot_of_scale (m : ℕ) {p q : Pair K} (h : (scale K 2).r p q)
    (hp : ∃ x : K, oddTorsionForm m p.val.1 p.val.2 x=0) :
    ∃ x : K, oddTorsionForm m q.val.1 q.val.2 x=0 := by
  obtain ⟨u,hA,hB⟩ := h
  obtain ⟨x,hx⟩ := hp
  refine ⟨(u:K)^2*x,?_⟩
  rw [hA,hB]
  change oddTorsionForm m ((u:K)^4*p.val.1) ((u:K)^6*p.val.2) ((u:K)^2*x)=0
  rw [oddTorsionForm_scale,hx,mul_zero]

omit [NumberField K] in
theorem classOddRoot_pair (m : ℕ) (p : Pair K) :
    classOddRoot m (pairClass p) ↔ ∃ x : K, oddTorsionForm m p.val.1 p.val.2 x=0 := by
  have h := Quotient.exact (Quotient.out_eq (pairClass p))
  exact ⟨oddRoot_of_scale m h,oddRoot_of_scale m ((scale K 2).iseqv.symm h)⟩

def heightOddRootSample (m : ℕ) (F : Family K) (h : FiniteCutoffs F) (M Y : ℝ) : Finset (IsoClass K) :=
  (heightSample F h M Y).filter fun E => regularClass E = true ∧ classOddRoot m E

theorem heightOddRootSample_bound (m : ℕ) (F : Family K) (h : FiniteCutoffs F) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ((heightOddRootSample m F h M Y).card:ℝ) ≤ C*Y^(1/2:ℝ) := by
  let := Fintype.ofFinite (ClassGroup (𝓞 K))
  choose C hC hb using fun c : ClassGroup (𝓞 K) => rawOddRootSample_bound m (chosenContent c)
  refine ⟨(∑ c, C c)*2^(1/2:ℝ),mul_nonneg (Finset.sum_nonneg fun c _ => hC c) (by positivity),fun Y hY' => ?_⟩
  have hY := zero_lt_one.trans_le hY'
  let T (c : ClassGroup (𝓞 K)) := (rawOddRootSample m (chosenContent c) (2*Y)).image pairClass
  have hsub : heightOddRootSample m F h M Y ⊆ Finset.univ.biUnion T := by
    intro E hE
    obtain ⟨hh,hreg,hroot⟩ := Finset.mem_filter.mp hE
    obtain ⟨p,hp,hc,hr⟩ := classContent_region E
    change pairClass p = E at hp
    have ⟨ha,hb'⟩ := (regular_pairClass_iff p).mp (hp.symm ▸ hreg)
    have he := pairHeightAt_eq (chosenContent (classContent E)) 1 p (by simpa using hc)
    simp only [Submonoid.coe_one,map_one,Nat.cast_one,one_pow,one_mul] at he
    have hH := (Finset.mem_filter.mp hh).2
    refine Finset.mem_biUnion.mpr ⟨classContent E,Finset.mem_univ _,Finset.mem_image.mpr ⟨p,?_,hp⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_rawPairs _ _ _).mpr ⟨ha,hb',hr,hc.le,?_⟩,(classOddRoot_pair m p).mp (hp.symm ▸ hroot)⟩
    rw [he]
    change correctedHeight (pairClass p) < 2*Y
    rw [hp]
    linarith
  calc
    _ ≤ ((Finset.univ.biUnion T).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c, ((T c).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ c, (C c)*(2*Y)^(1/2:ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      exact (by exact_mod_cast Finset.card_image_le : ((T c).card:ℝ) ≤ (rawOddRootSample m (chosenContent c) (2*Y)).card).trans
        (hb c (2*Y) (by linarith))
    _ = _ := by rw [← Finset.sum_mul,Real.mul_rpow (by norm_num) hY.le,mul_assoc]

theorem rationalOddTorsion_classRoot (m : ℕ) (hm : m=3 ∨ m=5) (E : IsoClass K)
    (P : (shortCurve E.out).toAffine.Point) (hP : P ≠ 0) (h : m • P = 0) : classOddRoot m E := by
  rcases hm with rfl|rfl
  · simpa [classOddRoot,oddTorsionForm] using rationalThreeTorsion_has_root E.out P hP h
  · simpa [classOddRoot,oddTorsionForm] using rationalFiveTorsion_has_root E.out P hP h

end SelmerRank
