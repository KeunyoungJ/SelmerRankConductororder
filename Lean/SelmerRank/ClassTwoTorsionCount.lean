import SelmerRank.RawTwoTorsionCount

set_option autoImplicit false
noncomputable section
open NumberField
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def classCubicRoot (E : IsoClass K) : Prop :=
  ∃ x : K, x^3+E.out.val.1*x+E.out.val.2=0

omit [NumberField K] in
theorem cubicRoot_of_scale {p q : Pair K} (h : (scale K 2).r p q)
    (hp : ∃ x : K, x^3+p.val.1*x+p.val.2=0) :
    ∃ x : K, x^3+q.val.1*x+q.val.2=0 := by
  obtain ⟨u,hA,hB⟩ := h
  obtain ⟨x,hx⟩ := hp
  refine ⟨(u:K)^2*x,?_⟩
  rw [hA,hB]
  change ((u:K)^2*x)^3+((u:K)^4*p.val.1)*((u:K)^2*x)+(u:K)^6*p.val.2=0
  linear_combination (u:K)^6*hx

omit [NumberField K] in
theorem classCubicRoot_pair (p : Pair K) :
    classCubicRoot (pairClass p) ↔ ∃ x : K, x^3+p.val.1*x+p.val.2=0 := by
  have h := Quotient.exact (Quotient.out_eq (pairClass p))
  exact ⟨cubicRoot_of_scale h,cubicRoot_of_scale ((scale K 2).iseqv.symm h)⟩

def heightCubicRootSample (F : Family K) (h : FiniteCutoffs F) (M Y : ℝ) : Finset (IsoClass K) :=
  (heightSample F h M Y).filter fun E => regularClass E = true ∧ classCubicRoot E

theorem heightCubicRootSample_bound (F : Family K) (h : FiniteCutoffs F) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 < Y →
      ((heightCubicRootSample F h M Y).card:ℝ) ≤ C*Y^(1/2:ℝ) := by
  let := Fintype.ofFinite (ClassGroup (𝓞 K))
  choose C hC hb using fun c : ClassGroup (𝓞 K) => rawCubicRootSample_bound (chosenContent c)
  refine ⟨(∑ c, C c)*2^(1/2:ℝ),mul_nonneg (Finset.sum_nonneg fun c _ => hC c) (by positivity),fun Y hY => ?_⟩
  let T (c : ClassGroup (𝓞 K)) := (rawCubicRootSample (chosenContent c) (2*Y)).image pairClass
  have hsub : heightCubicRootSample F h M Y ⊆ Finset.univ.biUnion T := by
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
    refine ⟨(mem_rawPairs _ _ _).mpr ⟨ha,hb',hr,hc.le,?_⟩,(classCubicRoot_pair p).mp (hp.symm ▸ hroot)⟩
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
      exact (by exact_mod_cast Finset.card_image_le : ((T c).card:ℝ) ≤ (rawCubicRootSample (chosenContent c) (2*Y)).card).trans
        (hb c (2*Y) (by positivity))
    _ = _ := by rw [← Finset.sum_mul,Real.mul_rpow (by norm_num) hY.le,mul_assoc]

theorem noRationalTwoTorsion_of_not_classCubicRoot (E : IsoClass K)
    (h : ¬classCubicRoot E) : NoRationalTwoTorsion (shortCurve E.out) :=
  noRationalTwoTorsion_of_no_root E.out (fun x hx => h ⟨x,hx⟩)

end SelmerRank
