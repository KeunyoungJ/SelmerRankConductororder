import SelmerRank.HigherHilbertReciprocity

/-! Local norm equations give symmetry before one uses the local
index theorem to obtain bilinearity and finite support. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem hilbert_norm_swap {F : Type} [Field F] [CharZero F] (d a : Fˣ) :
    a ∈ quadraticNorms d → d ∈ quadraticNorms a := by
  rintro ⟨x,y,h⟩
  by_cases hy : y = 0
  · rw [hy,zero_pow (by decide),mul_zero,sub_zero] at h
    have hx : x ≠ 0 := fun he => a.ne_zero (h.symm.trans (by rw [he]; simp))
    refine ⟨(d.val+1)/2,(1-d.val)/(2*x),?_⟩
    rw [←h]
    field_simp
    ring
  · refine ⟨x/y,1/y,?_⟩
    rw [←h]
    field_simp
    ring

theorem hilbert_norm_symm {F : Type} [Field F] [CharZero F] (d a : Fˣ) :
    normBit d a = normBit a d := by
  simp only [normBit,show a ∈ quadraticNorms d ↔ d ∈ quadraticNorms a from
    ⟨hilbert_norm_swap d a,hilbert_norm_swap a d⟩]

variable {K : Type} [Field K] [NumberField K]

theorem hilbert_finite_index_dvd (v : FinitePrime K) (d : Kˣ) :
    (quadraticNorms (finiteUnitsMap v d)).index ∣ 2 := by
  by_cases he : ∀ r : LocalField v, r^2 ≠ (finiteUnitsMap v d).val
  · exact (hilbert_nonsplit_index v _ he).dvd
  obtain ⟨r,hr⟩ := not_forall.mp he
  exact hilbert_split_index _ r (not_not.mp hr)

theorem hilbert_finite_symm (v : FinitePrime K) (d a : Kˣ) :
    finiteHilbertBit v d a = finiteHilbertBit v a d :=
  hilbert_norm_symm _ _

theorem hilbert_infinite_symm (v : InfinitePlace K) (d a : Kˣ) :
    archHilbertBit v d a = archHilbertBit v a d := by
  let : CharZero v.Completion := charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
  exact hilbert_norm_symm _ _

theorem hilbert_finite_mul (v : FinitePrime K) (d a b : Kˣ) :
    finiteHilbertBit v d (a*b) = finiteHilbertBit v d a + finiteHilbertBit v d b := by
  rw [finiteHilbertBit,map_mul,normBit_mul _ (hilbert_finite_index_dvd v d)]
  rfl

theorem hilbert_infinite_mul (v : InfinitePlace K) (d a b : Kˣ) :
    archHilbertBit v d (a*b) = archHilbertBit v d a + archHilbertBit v d b := by
  rw [archHilbertBit,map_mul,normBit_mul _ (hilbert_arch_index v d)]
  rfl

theorem hilbert_finite_support (d a : Kˣ) : (fun v => finiteHilbertBit v d a).HasFiniteSupport := by
  have he : ∀ᶠ v in cofinite, v ∉ wildPlaces K :=
    eventually_cofinite.mpr ((wildPlaces K).finite_toSet.subset (fun v hv => Finset.mem_coe.mpr (not_not.mp hv)))
  exact eventually_cofinite.mp (show ∀ᶠ v in cofinite, finiteHilbertBit v d a = 0 from by
    filter_upwards [he,ordPrime_cofinite a,ordPrime_cofinite d] with v hv ha hd
    rw [mem_wildPlaces] at hv
    have hu := finiteUnitsMap_mem_units v a ha
    rw [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one] at hu
    exact (normBit_eq_zero _ _).mpr (hilbert_even_unit v hv d (by rw [hd]; exact dvd_zero _) _ hu))

def hilbertPair (d a : Kˣ) : ZMod 2 :=
  (∑ᶠ v : FinitePrime K, finiteHilbertBit v d a) + ∑ w : InfinitePlace K, archHilbertBit w d a

theorem hilbert_pair_symm (d a : Kˣ) : hilbertPair d a = hilbertPair a d := by
  unfold hilbertPair
  congr 1
  · exact finsum_congr (fun v => hilbert_finite_symm v d a)
  · exact Finset.sum_congr rfl (fun v _ => hilbert_infinite_symm v d a)

theorem hilbert_pair_mul (d a b : Kˣ) :
    hilbertPair d (a*b) = hilbertPair d a + hilbertPair d b := by
  unfold hilbertPair
  simp_rw [hilbert_finite_mul,hilbert_infinite_mul]
  rw [finsum_add_distrib (hilbert_finite_support d a) (hilbert_finite_support d b),Finset.sum_add_distrib]
  abel

theorem hilbert_pair_norm (d a : Kˣ) (h : a ∈ quadraticNorms d) : hilbertPair d a = 0 := by
  obtain ⟨x,y,he⟩ := h
  have hz {L : Type} [Field L] (f : K →+* L) :
      normBit (Units.map f.toMonoidHom d) (Units.map f.toMonoidHom a) = 0 := by
    apply (normBit_eq_zero _ _).mpr
    refine ⟨f x,f y,?_⟩
    change f x ^ 2 - f d.val * f y ^ 2 = f a.val
    rw [←map_pow,←map_pow,←map_mul,←map_sub,he]
  unfold hilbertPair
  rw [finsum_eq_zero_of_forall_eq_zero (f:=fun v => finiteHilbertBit v d a)
    (fun v => hz (algebraMap K (LocalField v))),Finset.sum_eq_zero
      (f:=fun v => archHilbertBit v d a) (fun v _ => hz (algebraMap K v.Completion)),add_zero]
end SelmerRank.HigherRecord

