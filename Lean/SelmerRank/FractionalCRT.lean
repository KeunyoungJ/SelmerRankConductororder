import SelmerRank.FractionalResidue

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def fractionalLocalResidueHom (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K) (n : ℕ) :
    (I : Submodule (𝓞 K) K) →+ (LocalIntegers v ⧸ localResidueIdeal v n) where
  toFun := fractionalLocalResidue I hI v n
  map_zero' := by
    unfold fractionalLocalResidue
    rw [show fractionalLocalMap I hI v 0 = 0 by
      apply Subtype.ext
      change _ * algebraMap K (LocalField v) 0 = 0
      rw [map_zero,mul_zero],map_zero]
  map_add' x y := by rw [fractionalLocalResidue,fractionalLocalMap_add,map_add]; rfl

theorem fractionalLocalResidue_smul (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K) (n : ℕ)
    (b : 𝓞 K) (x : (I : Submodule (𝓞 K) K)) :
    fractionalLocalResidueHom I hI v n (b • x) =
      residueQuotientMap v n b * fractionalLocalResidueHom I hI v n x := by
  change fractionalLocalResidue I hI v n (b • x) = _
  rw [fractionalLocalResidue,fractionalLocalMap_smul,map_mul]
  rfl

theorem fractionalLocalResidue_zero_iff (I : NFFractionalIdeal K) (hI : I ≠ 0) (v : FinitePrime K)
    (n : ℕ) (x : (I : Submodule (𝓞 K) K)) :
    fractionalLocalResidueHom I hI v n x = 0 ↔
      x.val = 0 ∨ FractionalIdeal.count K v I + n ≤ coeffOrder v x.val := by
  change fractionalLocalResidue I hI v n x = 0 ↔ _
  rw [fractionalLocalResidue,Ideal.Quotient.eq_zero_iff_mem,mem_localResidueIdeal]
  change localValuation v (_*algebraMap K (LocalField v) x.val) ≤ residueThreshold n ↔ _
  by_cases hx : x.val = 0
  · simp [hx]
  · rw [map_mul,localValuation_uniformizer,localValuation_algebraMap_exp v hx,← WithZero.exp_add,
      residueThreshold,WithZero.exp_le_exp]
    simp only [hx,false_or]
    omega

theorem primePowerCRT_coprime (S : Finset (FinitePrime K)) (n : S → ℕ) :
    Pairwise (fun (v w : S) => IsCoprime (v.val.asIdeal^n v) (w.val.asIdeal^n w)) := by
  intro v w hv
  have he : v.val.asIdeal ≠ w.val.asIdeal := fun h => hv (Subtype.ext (HeightOneSpectrum.ext h))
  exact (Ideal.isCoprime_of_isMaximal he).pow

theorem finiteResidueCRT (S : Finset (FinitePrime K)) (n : S → ℕ)
    (x : ∀ v : S, LocalIntegers v.val ⧸ localResidueIdeal v.val (n v)) :
    ∃ b : 𝓞 K, ∀ v : S, residueQuotientMap v.val (n v) b = x v := by
  choose y hy using fun v : S => residueQuotientMap_surjective v.val (n v) (x v)
  obtain ⟨b,hb⟩ := Ideal.pi_quotient_surjective (primePowerCRT_coprime S n)
    (fun v : S => Ideal.Quotient.mk (v.val.asIdeal^(n v)) (y v))
  refine ⟨b,fun v => ?_⟩
  have hh := congrArg (localResidueQuotientEquiv v.val (n v)) (hb v)
  change residueQuotientMap v.val (n v) b = residueQuotientMap v.val (n v) (y v) at hh
  exact hh.trans (hy v)

def fractionalResidueTuple (I : NFFractionalIdeal K) (hI : I ≠ 0) (S : Finset (FinitePrime K))
    (n : S → ℕ) (x : (I : Submodule (𝓞 K) K)) :
    ∀ v : S, LocalIntegers v.val ⧸ localResidueIdeal v.val (n v) :=
  fun v => fractionalLocalResidueHom I hI v.val (n v) x

theorem fractionalResidueTuple_surjective (I : NFFractionalIdeal K) (hI : I ≠ 0)
    (S : Finset (FinitePrime K)) (n : S → ℕ) :
    Function.Surjective (fractionalResidueTuple I hI S n) := by
  intro z
  choose x hx using fun v : S => fractionalLocalResidue_surjective I hI v.val (n v) (z v)
  choose b hb using fun v : S => finiteResidueCRT S n (fun w => if w = v then 1 else 0)
  refine ⟨∑ v : S, b v • x v,?_⟩
  funext w
  unfold fractionalResidueTuple
  rw [map_sum,Fintype.sum_eq_single w]
  · rw [fractionalLocalResidue_smul,hb w w,ite_eq_left rfl,one_mul]
    exact hx w
  · intro v hv
    rw [fractionalLocalResidue_smul,hb v w,ite_eq_right (Ne.symm hv),zero_mul]

theorem fractionalResidueTuple_eq_iff (I : NFFractionalIdeal K) (hI : I ≠ 0)
    (S : Finset (FinitePrime K)) (n : S → ℕ) (x y : (I : Submodule (𝓞 K) K)) :
    fractionalResidueTuple I hI S n x = fractionalResidueTuple I hI S n y ↔
      x.val-y.val ∈ I * (idealOfOrders (fun v => if hv : v ∈ S then n ⟨v,hv⟩ else 0):NFFractionalIdeal K) := by
  let f : FinitePrime K → ℕ := fun v => if hv : v ∈ S then n ⟨v,hv⟩ else 0
  have hf : ∀ᶠ v in Filter.cofinite, f v = 0 := by
    filter_upwards [(Filter.eventually_cofinite.mpr (by convert S.finite_toSet using 1; ext v; simp) :
      ∀ᶠ v in Filter.cofinite, v ∉ S)] with v hv
    simp [f,hv]
  let J : NFFractionalIdeal K := idealOfOrders f
  have hJ : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (idealOfOrders_nonzero f hf)
  change _ ↔ x.val-y.val ∈ I*J
  rw [fractionalIdeal_mem_iff_orders _ (mul_ne_zero hI hJ)]
  have he : fractionalResidueTuple I hI S n x = fractionalResidueTuple I hI S n y ↔
      ∀ v : S, fractionalLocalResidueHom I hI v.val (n v) (x-y) = 0 := by
    rw [funext_iff]
    apply forall_congr'
    intro v
    rw [map_sub,sub_eq_zero]
    rfl
  rw [he]
  simp_rw [fractionalLocalResidue_zero_iff]
  change (∀ v : S, x.val-y.val = 0 ∨ _) ↔ _
  by_cases hz : x.val-y.val = 0
  · simp [hz]
  · simp only [hz,false_or]
    constructor
    · intro h v
      rw [FractionalIdeal.count_mul _ _ hI hJ,idealOfOrders_count f hf]
      by_cases hv : v ∈ S
      · simpa [f,hv] using h ⟨v,hv⟩
      · have hh := ((fractionalIdeal_mem_iff_orders I hI (x.val-y.val)).mp (x-y).property).resolve_left hz v
        simpa [f,hv] using hh
    · intro h v
      have hh := h v.val
      rw [FractionalIdeal.count_mul _ _ hI hJ,idealOfOrders_count f hf] at hh
      simpa [f,v.property] using hh

end SelmerRank
