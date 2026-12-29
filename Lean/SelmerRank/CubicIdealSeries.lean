import SelmerRank.IntegralContentSeries
import SelmerRank.LocalDensitySeries
import SelmerRank.CubicDeterminant
import SelmerRank.ContactExtension
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.PSeries

/-! Ideal Dirichlet series, the removal of Euler factors, and the pole
comparison for the finite quotient in the tame cubic norm problem. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped NumberField Classical nonZeroDivisors Topology

namespace SelmerRank.CubicIdealSeries
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable {G : Type} [CommGroup G]


def prime (v : FinitePrime K) : IntegralContent K :=
  ⟨v.asIdeal,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

def Away (S : Finset (FinitePrime K)) (I : IntegralContent K) : Prop :=
  ∀ v ∈ S, ¬ v.asIdeal ∣ I.val

def classCount (R : Finset (FinitePrime K)) (f : IntegralContent K → G) (i : G)
    (X : ℝ) : ℕ :=
  Nat.card {I : IntegralContent K // Away R I ∧ f I = i ∧ (I.val.absNorm : ℝ) ≤ X}

theorem away_one (S : Finset (FinitePrime K)) : Away S 1 := by
  intro v _ h
  exact v.prime.not_isUnit (isUnit_of_dvd_one h)

theorem away_insert (S : Finset (FinitePrime K)) (v : FinitePrime K) (I : IntegralContent K) :
    Away (insert v S) I ↔ ¬ v.asIdeal ∣ I.val ∧ Away S I := by simp [Away]

theorem away_union (S T : Finset (FinitePrime K)) (I : IntegralContent K) :
    Away (S ∪ T) I ↔ Away S I ∧ Away T I := by simp [Away,or_imp,forall_and]

theorem away_prime_mul {S : Finset (FinitePrime K)} {v : FinitePrime K} (hv : v ∉ S)
    (I : IntegralContent K) : Away S (prime v * I) ↔ Away S I := by
  constructor
  · intro h w hw hI
    exact h w hw (dvd_mul_of_dvd_right hI _)
  · intro h w hw hI
    have hne : w ≠ v := by rintro rfl; exact hv hw
    exact h w hw ((HeightOneSpectrum.isCoprime_of_ne w v hne).dvd_of_dvd_mul_left hI)

theorem exists_prime_dvd {I : IntegralContent K} (hI : I ≠ 1) :
    ∃ v : FinitePrime K, v.asIdeal ∣ I.val := by
  have ht : I.val ≠ ⊤ := fun he => hI (Subtype.ext (he.trans Ideal.one_eq_top.symm))
  obtain ⟨p,hp,hIp⟩ := Ideal.exists_le_maximal _ ht
  have hn : p ≠ ⊥ := by
    rintro rfl
    exact (nonZeroDivisors.ne_zero I.property) (le_bot_iff.mp hIp)
  exact ⟨⟨p,hp.isPrime,hn⟩,Ideal.dvd_iff_le.mpr hIp⟩

def weight (s : ℝ) (I : IntegralContent K) : ℝ := 1 / (I.val.absNorm : ℝ)^s

@[simp] theorem weight_one (s : ℝ) : weight s (1 : IntegralContent K) = 1 := by
  simp [weight]

theorem weight_nonneg (s : ℝ) (I : IntegralContent K) : 0 ≤ weight s I := by
  unfold weight
  positivity

theorem weight_mul (s : ℝ) (I J : IntegralContent K) :
    weight s (I * J) = weight s I * weight s J := by
  simp only [weight,Submonoid.coe_mul,map_mul,Nat.cast_mul,Real.mul_rpow
    (Nat.cast_nonneg _) (Nat.cast_nonneg _),one_div,mul_inv]

theorem weight_prime (s : ℝ) (v : FinitePrime K) :
    weight s (prime v) = 1 / primeNorm v ^ s := rfl

theorem weight_prime_lt_one {s : ℝ} (hs : 0 < s) (v : FinitePrime K) :
    weight s (prime v) < 1 := by
  rw [weight_prime,one_div]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (lt_of_lt_of_le (by norm_num) (primeNorm_two_le v)) hs)

def series (s : ℝ) (P : IntegralContent K → Prop) : ℝ :=
  ∑' I, if P I then weight s I else 0

theorem summable_weight {s : ℝ} (hs : 1 < s) (P : IntegralContent K → Prop) :
    Summable (fun I => if P I then weight s I else 0) := by
  apply Summable.of_nonneg_of_le _ _ (integralContent_norm_series (K:=K) hs)
  · intro I
    split <;> [exact weight_nonneg _ _;exact le_rfl]
  · intro I
    split <;> [exact le_rfl;exact weight_nonneg _ _]

theorem series_congr {P Q : IntegralContent K → Prop} (s : ℝ)
    (h : ∀ I, P I ↔ Q I) : series s P = series s Q := by rw [funext fun I => propext (h I)]

theorem series_nonneg (s : ℝ) (P : IntegralContent K → Prop) : 0 ≤ series s P :=
  tsum_nonneg fun I => by split <;> [exact weight_nonneg _ _;exact le_rfl]

theorem series_mono {s : ℝ} (hs : 1 < s) {P Q : IntegralContent K → Prop}
    (h : ∀ I, P I → Q I) : series s P ≤ series s Q := by
  apply (summable_weight hs P).tsum_le_tsum _ (summable_weight hs Q)
  intro I
  by_cases hp : P I
  · simp only [ite_eq_left hp,ite_eq_left (h I hp),le_refl]
  · rw [ite_eq_right hp]
    split <;> [exact weight_nonneg _ _;exact le_rfl]

/-- Multiplication by a prime ideal reindexes the sum over the ideals it divides. -/
theorem series_remove_prime {s : ℝ} (hs : 1 < s) (v : FinitePrime K)
    (P : IntegralContent K → Prop) :
    series s (fun I => ¬ v.asIdeal ∣ I.val ∧ P I) =
      series s P - weight s (prime v) * series s (fun I => P (prime v * I)) := by
  let d : Set (IntegralContent K) := {I | prime v ∣ I}
  let F := fun I => if P I then weight s I else 0
  have hf : Summable F := summable_weight hs P
  have hd : (∑' I, d.indicator F I) = weight s (prime v) * series s (fun I => P (prime v * I)) := by
    rw [←tsum_subtype,series,←tsum_mul_left]
    refine ((Equiv.dvd (prime v)).tsum_eq (fun I => F I.val)).symm.trans ?_
    apply tsum_congr
    intro I
    simp only [F,Equiv.dvd_apply,weight_mul,mul_ite,mul_zero]
  rw [←hd,show series s P = ∑' I, F I from rfl,←hf.tsum_sub (hf.indicator d)]
  apply tsum_congr
  intro I
  have hm : I ∈ d ↔ v.asIdeal ∣ I.val := nonZeroDivisors_dvd_iff_dvd_coe
  by_cases h : v.asIdeal ∣ I.val
  · simp [Set.indicator_of_mem (hm.mpr h),h]
  · simp [Set.indicator_of_notMem (mt hm.mp h),F,h]

/-- Exhausting all primes leaves only the unit ideal. -/
theorem series_tendsto {s : ℝ} (hs : 1 < s) (P : IntegralContent K → Prop) :
    Tendsto (fun S : Finset (FinitePrime K) => series s (fun I => Away S I ∧ P I))
      atTop (𝓝 (if P 1 then (1:ℝ) else 0)) := by
  let F := fun (S : Finset (FinitePrime K)) (I : IntegralContent K) =>
    if Away S I ∧ P I then weight s I else 0
  let H := fun I : IntegralContent K => if I = 1 then (if P 1 then (1:ℝ) else 0) else 0
  have h (I : IntegralContent K) : Tendsto (fun S => F S I) atTop (𝓝 (H I)) := by
    by_cases hI : I = 1
    · subst I
      simp [F,H,away_one]
    obtain ⟨v,hv⟩ := exists_prime_dvd hI
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinitePrime K))] with S hS
    have hnot : ¬ Away S I := fun hA => hA v (hS (Finset.mem_singleton_self v)) hv
    simp [H,hI,F,hnot]
  have hb : ∀ᶠ S in atTop, ∀ I, ‖F S I‖ ≤ weight s I := by
    refine Eventually.of_forall fun S I => ?_
    rw [Real.norm_eq_abs]
    unfold F
    split
    · exact (abs_of_nonneg (weight_nonneg _ _)).le
    · rw [abs_zero]
      exact weight_nonneg _ _
  have ht := tendsto_tsum_of_dominated_convergence (integralContent_norm_series hs) h hb
  rw [show (∑' I, H I) = if P 1 then (1:ℝ) else 0 by simp [H]] at ht
  apply ht.congr
  intro S
  apply tsum_congr
  intro I
  by_cases H' : Away S I ∧ P I <;> simp [F,H']


/-- Regroup a series over nonzero integral ideals by absolute norm.
This applies both to the full series and to its individual class sums. -/
def coeff (P : IntegralContent K → Prop) (n : ℕ) : ℕ :=
  Nat.card {I : Subtype P // I.val.val.absNorm = n}

theorem finite_coeff (P : IntegralContent K → Prop) (n : ℕ) :
    {I : Subtype P | I.val.val.absNorm = n}.Finite := by
  apply Set.Finite.of_finite_image (f := fun I : Subtype P => I.val.val) _
    (Subtype.val_injective.comp Subtype.val_injective).injOn
  apply (Ideal.finite_setOfPred_absNorm_eq n).subset
  rintro _ ⟨I,hI,rfl⟩
  exact hI

theorem coeff_zero (P : IntegralContent K → Prop) : coeff P 0 = 0 := by
  let : IsEmpty {I : Subtype P // I.val.val.absNorm = 0} :=
    ⟨fun I => (Ideal.absNorm_pos_of_nonZeroDivisors I.val.val).ne' I.property⟩
  simp [coeff]

theorem coeff_sum (P : IntegralContent K → Prop) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), coeff P k =
      Nat.card {I : IntegralContent K // P I ∧ (I.val.absNorm : ℝ) ≤ n} := by
  unfold coeff
  rw [←Finset.card_preimage_eq_sum_card_image_eq
    (f:=fun I : Subtype P => I.val.val.absNorm) (fun k _ => finite_coeff P k)]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter P
    (fun I => (I.val.absNorm : ℝ) ≤ n))
  exact Equiv.subtypeEquivRight fun I => by simp

theorem hasSum_series {s : ℝ} (hs : 1 < s) (P : IntegralContent K → Prop) :
    HasSum (fun n : ℕ => (coeff P n : ℝ) * (1 / (n : ℝ)^s)) (series s P) := by
  have h : HasSum (fun I : Subtype P => weight s I.val) (series s P) := by
    have hf : Summable (fun I : Subtype P => weight s I.val) :=
      (integralContent_norm_series (K:=K) hs).subtype P
    convert hf.hasSum using 1
    change _ = ∑' I : {I : IntegralContent K | P I}, weight s I.val
    rw [tsum_subtype]
    apply tsum_congr
    intro I
    by_cases hI : P I <;> simp [Set.indicator,hI]
  refine (h.tsum_fiberwise (fun I : Subtype P => I.val.val.absNorm)).congr_fun ?_
  intro n
  let : Fintype {I : Subtype P // I.val.val.absNorm = n} := (finite_coeff P n).fintype
  change _ = ∑' I : {I : Subtype P // I.val.val.absNorm = n}, weight s I.val.val
  rw [tsum_fintype]
  unfold coeff
  rw [Nat.card_eq_fintype_card,←Finset.card_univ,←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_congr rfl
  intro I _
  simp [weight,I.property]

def zeta (s : ℝ) (S : Finset (FinitePrime K)) : ℝ := series s (Away S)

@[simp] theorem away_empty (I : IntegralContent K) : Away ∅ I := by simp [Away]

theorem coeff_all (K : Type) [Field K] [NumberField K] {n : ℕ} (hn : n ≠ 0) :
    coeff (Away (K:=K) ∅) n = Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} := by
  apply Nat.card_congr
  exact {
    toFun := fun I => ⟨I.val.val.val,I.property⟩
    invFun := fun J => ⟨⟨⟨J.val,mem_nonZeroDivisors_of_ne_zero (by
      intro h
      exact hn (J.property.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h)))⟩,away_empty _⟩,J.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem zeta_eq_dedekindZeta (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    (zeta (K:=K) s ∅ : ℂ) = dedekindZeta K s := by
  rw [zeta,←(hasSum_series hs _).tsum_eq,Complex.ofReal_tsum,dedekindZeta,LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn,coeff_zero]
  rw [LSeries.term_of_ne_zero hn,coeff_all K hn]
  simp [Complex.ofReal_cpow (Nat.cast_nonneg n) s,div_eq_mul_inv]

theorem tendsto_zeta_full (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => (s-1)*zeta (K:=K) s ∅) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  simp [←zeta_eq_dedekindZeta K hs]

theorem zeta_insert {s : ℝ} (hs : 1 < s) {S : Finset (FinitePrime K)}
    {v : FinitePrime K} (hv : v ∉ S) :
    zeta s (insert v S) = (1-weight s (prime v))*zeta s S := by
  unfold zeta
  rw [series_congr s (away_insert S v), series_remove_prime hs v,
    series_congr s (away_prime_mul hv), sub_mul, one_mul]

theorem zeta_union {s : ℝ} (hs : 1 < s) {S T : Finset (FinitePrime K)}
    (hd : Disjoint T S) :
    zeta s (T ∪ S) = (∏ v ∈ T, (1-weight s (prime v)))*zeta s S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert v T hv ih =>
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.insert_union,zeta_insert hs (by simp [hv,hd.1]),ih hd.2,
      Finset.prod_insert hv,mul_assoc]

theorem zeta_residue (S : Finset (FinitePrime K)) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (fun s : ℝ => (s-1)*zeta s S) (𝓝[>] 1) (𝓝 r) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,dedekindZeta_residue_pos K,tendsto_zeta_full K⟩
  | @insert v S hv ih =>
    obtain ⟨r,hr,ht⟩ := ih
    have hf : ContinuousAt (fun s => 1-weight s (prime v)) 1 := by
      simp only [weight_prime]
      have h := primeNorm_pos v
      fun_prop (disch:=positivity)
    refine ⟨_,mul_pos (sub_pos.mpr (weight_prime_lt_one zero_lt_one v)) hr,?_⟩
    refine (hf.continuousWithinAt.tendsto.mul ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [zeta_insert hs hv]
    ring

theorem tendsto_zeta (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Tendsto (zeta (K:=K) s) atTop (𝓝 1) := by
  unfold zeta
  simpa using series_tendsto (K:=K) hs (fun _ => True)

section ClassMatrix

variable (R : Finset (FinitePrime K)) (f : IntegralContent K → G)

def classSeries (s : ℝ) (i : G) : ℝ := series s (fun I => Away R I ∧ f I = i)

def M (s : ℝ) (S : Finset (FinitePrime K)) : Matrix G G ℝ :=
  Matrix.of fun i j => classSeries (S ∪ R) f s (i*j⁻¹)

def x (s : ℝ) (v : FinitePrime K) : ℝ := if v ∈ R then 0 else weight s (prime v)

theorem x_bounds {s : ℝ} (hs : 1 < s) (v : FinitePrime K) : 0 ≤ x R s v ∧ x R s v ≤ 1 := by
  unfold x
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨weight_nonneg _ _,(weight_prime_lt_one (zero_lt_one.trans hs) v).le⟩

theorem M_insert
    (hf : ∀ v, v ∉ R → ∀ I, Away R I → f (prime v * I) = f (prime v)*f I)
    {s : ℝ} (hs : 1 < s) (S : Finset (FinitePrime K)) (v : FinitePrime K) (hv : v ∉ S)
    (i j : G) : M R f s (insert v S) i j =
      M R f s S i j - x R s v * M R f s S ((f (prime v))⁻¹*i) j := by
  simp only [M, Matrix.of_apply, Finset.insert_union, classSeries, x]
  by_cases hr : v ∈ R
  · simp [hr,Finset.insert_eq_of_mem (Finset.mem_union_right S hr)]
  have hvr : v ∉ S ∪ R := by simp [hv,hr]
  rw [ite_eq_right hr]
  let P : IntegralContent K → Prop := fun I => Away (S ∪ R) I ∧ f I = i*j⁻¹
  rw [series_congr s (Q:=fun I => ¬ v.asIdeal ∣ I.val ∧ P I)
    (fun I => by simp only [P,away_insert,and_assoc]),series_remove_prime hs v]
  congr 2
  apply series_congr
  intro I
  simp only [P,away_prime_mul hvr, and_congr_right_iff]
  intro hi
  rw [hf v hr I ((away_union S R I).mp hi).2,mul_assoc,eq_inv_mul_iff_mul_eq]

theorem tendsto_M [DecidableEq G] (hf : f 1 = 1) {s : ℝ} (hs : 1 < s) :
    Tendsto (M R f s) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have ht := series_tendsto hs (fun I => Away R I ∧ f I = i*j⁻¹)
  have he : (1:G) = i*j⁻¹ ↔ i = j := eq_comm.trans mul_inv_eq_one
  rw [Matrix.one_apply]
  simp only [away_one,hf,true_and,he] at ht
  refine ht.congr fun S => ?_
  exact series_congr s (fun I => by simp [away_union,and_assoc])

end ClassMatrix

section Extension
variable [Algebra K L]

def above (L : Type) [Field L] [NumberField L] [Algebra K L] (S : Finset (FinitePrime K)) :
    Finset (FinitePrime L) := S.biUnion fun v => primesAbove v

@[simp] theorem mem_above (S : Finset (FinitePrime K)) (w : FinitePrime L) :
    w ∈ above L S ↔ underPrime K w ∈ S := by simp [above]

theorem tendsto_above (R : Finset (FinitePrime K)) :
    Tendsto (fun S => above L (S ∪ R)) atTop atTop := by
  refine tendsto_atTop.mpr fun T => ?_
  filter_upwards [eventually_ge_atTop (T.image (underPrime K))] with S hS
  intro w hw
  exact (mem_above _ _).mpr (Finset.mem_union_left _ (hS (Finset.mem_image_of_mem _ hw)))

variable (L) (R : Finset (FinitePrime K))

def Z (s : ℝ) (S : Finset (FinitePrime K)) : ℝ := zeta s (above L (S ∪ R))

def c (s : ℝ) (v : FinitePrime K) : ℝ :=
  if v ∈ R then 1 else ∏ w ∈ primesAbove (K:=L) v, (1-weight s (prime w))

theorem Z_insert {s : ℝ} (hs : 1 < s) (S : Finset (FinitePrime K)) (v : FinitePrime K)
    (hv : v ∉ S) : Z L R s (insert v S) = c L R s v * Z L R s S := by
  unfold Z c
  rw [Finset.insert_union]
  by_cases hr : v ∈ R
  · simp [hr,Finset.insert_eq_of_mem (Finset.mem_union_right S hr)]
  have he : above L (insert v (S ∪ R)) = primesAbove v ∪ above L (S ∪ R) := by
    ext w
    simp
  rw [ite_eq_right hr,he]
  apply zeta_union hs
  exact Finset.disjoint_left.mpr fun w h => by simp [(mem_primesAbove _ _).mp h,hv,hr]

theorem tendsto_Z {s : ℝ} (hs : 1 < s) : Tendsto (Z L R s) atTop (𝓝 1) :=
  (tendsto_zeta L hs).comp (tendsto_above R)

theorem residue_Z : ∃ r : ℝ, 0 < r ∧ Tendsto (fun s : ℝ => (s-1)*Z L R s ∅)
    (𝓝[>] 1) (𝓝 r) := by simpa [Z] using zeta_residue (above L R)

theorem weight_liesOver (s : ℝ) (v : FinitePrime K) (w : FinitePrime L)
    (hw : w ∈ primesAbove v) :
    weight s (prime w) = weight s (prime v)^w.asIdeal.inertiaDeg (𝓞 K) := by
  let : w.asIdeal.LiesOver v.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_primesAbove v w).mp hw)).symm⟩
  rw [weight_prime,weight_prime,←primeNorm_liesOver v w,
    ←Real.rpow_natCast_mul (primeNorm_pos v).le, mul_comm,
    Real.rpow_mul_natCast (primeNorm_pos v).le, div_pow,one_pow]

variable [IsGalois K L]

/-- One inertia degree on an unramified prime fiber in a cubic Galois extension. -/
theorem degree_card (hd : Module.finrank K L = 3)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {v : FinitePrime K} (hv : v ∉ R) :
    ∃ d : ℕ, (primesAbove (K:=L) v).card * d = 3 ∧
      ∀ w : FinitePrime L, w ∈ primesAbove v → w.asIdeal.inertiaDeg (𝓞 K) = d := by
  have hsum := (sum_ramification_inertia_primes (K:=L) v).trans hd
  have hne : (primesAbove (K:=L) v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hsum
    exact (by decide : (0:ℕ) ≠ 3) hsum
  obtain ⟨w₀,hw₀⟩ := hne
  let : w₀.asIdeal.LiesOver v.asIdeal :=
    ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_primesAbove v w₀).mp hw₀)).symm⟩
  have hd' (w : FinitePrime L) (hw : w ∈ primesAbove v) :
      w.asIdeal.inertiaDeg (𝓞 K) = w₀.asIdeal.inertiaDeg (𝓞 K) := by
    let : w.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal ((mem_primesAbove v w).mp hw)).symm⟩
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal w.asIdeal w₀.asIdeal (L ≃ₐ[K] L)
  refine ⟨_,?_,hd'⟩
  rw [←hsum,←smul_eq_mul,←Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [he w (by rwa [(mem_primesAbove v w).mp hw]),one_mul,hd' w hw]

theorem local_factor (f : IntegralContent K → G) (hd : Module.finrank K L = 3)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 3 → f (prime v) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (s : ℝ) (v : FinitePrime K) :
    CubicDeterminant.Factor (f (prime v)) (x R s v) (c L R s v) := by
  by_cases hv : v ∈ R
  · exact Or.inr (by simp [c,x,hv])
  obtain ⟨d,hc,hdeg⟩ := degree_card L R hd he hv
  have hc' : c L R s v = (1-weight s (prime v)^d)^(primesAbove (K:=L) v).card := by
    rw [c,ite_eq_right hv,←Finset.prod_const]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [weight_liesOver L s v w hw,hdeg w hw]
  rw [hc',x,ite_eq_right hv]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ⟨d,hc.symm⟩ with h | h
  · rw [h,one_mul] at hc
    exact Or.inr (by rw [h,pow_one,hc])
  · rw [h] at hc
    have hd1 : d = 1 := by omega
    exact Or.inl ⟨hsplit v hv h,by rw [h,hd1,pow_one]⟩

end Extension

section Abel

/-- The difference of two successive weights is uniformly summable
after multiplication by a counting error of order strictly below one. -/
theorem weight_difference {s x : ℝ} (hs : 1 < s) (hs' : s ≤ 2) (hx : 1 ≤ x) :
    |1/(x+1)^s - 1/x^s| ≤ 2/x^2 := by
  have hx0 := zero_lt_one.trans_le hx
  have hy : 0 < x+1 := by positivity
  have hx' := Real.rpow_pos_of_pos hx0 s
  have hy' := Real.rpow_pos_of_pos hy s
  have hle : 1/(x+1)^s ≤ 1/x^s := by
    exact one_div_le_one_div_of_le hx'
      (Real.rpow_le_rpow hx0.le (by linarith) (zero_lt_one.trans hs).le)
  have he : 1/(x+1)^s = 1/x^s * (x/(x+1))^s := by
    rw [Real.div_rpow hx0.le hy.le]
    field_simp
  have hd : (x/(x+1))^2 ≤ (x/(x+1))^s := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one hy).mpr (by linarith)) hs'
  have hsub : 1 - (x/(x+1))^2 ≤ 2/x := by
    field_simp
    nlinarith
  have hw : 1/x^s ≤ 1/x := by
    apply one_div_le_one_div_of_le hx0
    simpa using Real.rpow_le_rpow_of_exponent_le hx hs.le
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle),he]
  calc
    _ = 1/x^s * (1 - (x/(x+1))^s) := by ring
    _ ≤ 1/x^s * (2/x) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_left hd 1).trans hsub) (by positivity)
    _ ≤ 1/x * (2/x) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

def abelBound (a C : ℝ) : ℝ := C + ∑' n : ℕ, 2*C*(n:ℝ)^(a-2)

theorem abel_bound {s a C T : ℝ} {A : ℕ → ℝ} (hs : 1 < s) (hs' : s ≤ 2)
    (ha : a < 1) (hC : 0 ≤ C) (hA0 : A 0 = 0)
    (hA : ∀ n : ℕ, 1 ≤ n → |∑ k ∈ Finset.range (n+1), A k| ≤ C*(n:ℝ)^a)
    (hT : HasSum (fun n : ℕ => A n * (1 / (n:ℝ)^s)) T) :
    |T| ≤ abelBound a C := by
  let w (n : ℕ) := 1 / (n:ℝ)^s
  let B (n : ℕ) := ∑ k ∈ Finset.range (n+1), A k
  have hb (n : ℕ) (hn : 1 ≤ n) : |B n * w n| ≤ C := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 < (n:ℝ)^s := by positivity
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w n by unfold w; positivity)]
    unfold w
    rw [mul_one_div,div_le_iff₀ hp]
    exact (hA n hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (ha.trans hs).le) hC)
  have hdiff (n : ℕ) : |B n * (w (n+1)-w n)| ≤ 2*C*(n:ℝ)^(a-2) := by
    by_cases hn : n = 0
    · subst n
      have hz : B 0 = 0 := by simp [B,hA0]
      rw [hz,zero_mul,abs_zero]
      positivity
    have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have h1' : 1 ≤ (n:ℝ) := by exact_mod_cast h1
    have hpos := zero_lt_one.trans_le h1'
    have hw : |w (n+1)-w n| ≤ 2/(n:ℝ)^2 := by
      simpa only [w,Nat.cast_add,Nat.cast_one] using weight_difference hs hs' h1'
    rw [abs_mul]
    refine (mul_le_mul (hA n h1) hw (abs_nonneg _) (by positivity)).trans ?_
    rw [Real.rpow_sub hpos,Real.rpow_two]
    exact le_of_eq (by ring)
  have hsum : Summable (fun n : ℕ => 2*C*(n:ℝ)^(a-2)) :=
    (Real.summable_nat_rpow.mpr (show a-2 < -1 by linarith)).mul_left _
  apply le_of_tendsto hT.tendsto_sum_nat.abs
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  obtain _ | n := N
  · omega
  have hn : 1 ≤ n := by omega
  change |∑ i ∈ Finset.range (n+1), A i • w i| ≤ _
  rw [Finset.sum_range_by_parts',Nat.add_sub_cancel]
  simp only [smul_eq_mul]
  apply (abs_sub _ _).trans
  apply add_le_add (hb n hn)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (fun k _ => hdiff k)).trans
    (hsum.sum_le_tsum _ (fun _ _ => by positivity))

end Abel

section Classes
variable (R : Finset (FinitePrime K)) (f : IntegralContent K → G)

omit [CommGroup G] in
theorem classCount_eq (i : G) (n : ℕ) :
    classCount R f i n =
    ∑ k ∈ Finset.range (n+1), coeff (fun I => Away R I ∧ f I = i) k := by
  rw [coeff_sum]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _ => and_assoc.symm)

omit [CommGroup G] in
theorem classSeries_sub_bound (i j : G) {a C s : ℝ} (ha : a < 1) (hC : 0 ≤ C)
    (hcount : ∀ X : ℝ, 1 ≤ X →
      |(classCount R f i X : ℝ) - classCount R f j X| ≤ C*X^a)
    (hs : 1 < s) (hs' : s ≤ 2) :
    |classSeries R f s i - classSeries R f s j| ≤ abelBound a C := by
  let P := fun i I => Away R I ∧ f I = i
  let A := fun n => (coeff (P i) n : ℝ) - coeff (P j) n
  apply abel_bound (A:=A) hs hs' ha hC (by simp [A,coeff_zero])
  · intro n hn
    have h := hcount n (by exact_mod_cast hn)
    rw [classCount_eq,classCount_eq,Nat.cast_sum,Nat.cast_sum] at h
    simpa only [A,Finset.sum_sub_distrib] using h
  · refine ((hasSum_series hs (P i)).sub (hasSum_series hs (P j))).congr_fun ?_
    intro n
    exact sub_mul _ _ _

theorem pole_bound {a C : ℝ} (ha : a < 1) (hC : 0 ≤ C)
    (hcount : ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R f i X : ℝ) - classCount R f 1 X| ≤ C*X^a) :
    ∃ B : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), |(s-1)*classSeries R f s 1| ≤ B ∧
      ∀ i j, |M R f s ∅ i j - classSeries R f s 1| ≤ B := by
  obtain ⟨r,_,ht⟩ := zeta_residue R
  refine ⟨max (r+1) (abelBound a C),?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (show r < r+1 by linarith),
    (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with s (hs : 1 < s) hr hs'
  constructor
  · have hle : classSeries R f s 1 ≤ zeta s R := series_mono hs (fun _ h => h.1)
    have hnn : 0 ≤ classSeries R f s 1 := series_nonneg _ _
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) hnn)]
    exact (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hs.le)).trans
      (hr.le.trans (le_max_left _ _))
  · intro i j
    rw [M, Matrix.of_apply, Finset.empty_union]
    exact (classSeries_sub_bound R f (i*j⁻¹) 1 ha hC
      (fun X hX => hcount X hX _) hs hs'.le).trans (le_max_right _ _)

end Classes

section Index
variable [Algebra K L] [IsGalois K L] [Fintype G]

/-- The index bound for labels of ideals prime to a finite exceptional set.
Only a power saving for differences of class counts is needed. -/
theorem ideal_index_bound (hd : Module.finrank K L = 3)
    (R : Finset (FinitePrime K)) (f : IntegralContent K → G) (hf1 : f 1 = 1)
    (hf : ∀ v, v ∉ R → ∀ I, Away R I → f (prime v * I) = f (prime v)*f I)
    (hg : ∀ g : G, g^3 = 1)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 3 → f (prime v) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hcount : ∃ a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R f i X : ℝ) - classCount R f 1 X| ≤ C*X^a) :
    Fintype.card G ≤ 3 := by
  obtain ⟨a,C,ha,hC,hcount⟩ := hcount
  obtain ⟨B,hpole⟩ := pole_bound R f ha hC hcount
  obtain ⟨r,hr,hres⟩ := residue_Z L R
  exact CubicDeterminant.index_bound (M R f) (Z L R) (fun v => f (prime v)) (x R) (c L R)
    (fun v => hg _) (fun _ hs => x_bounds R hs) (fun s _ => local_factor L R f hd hsplit he s)
    (fun _ hs => M_insert R f hf hs) (fun _ hs => Z_insert L R hs)
    (fun _ hs => tendsto_M R f hf1 hs) (fun _ hs => tendsto_Z L R hs)
    (fun s => classSeries R f s 1) B r hr hres hpole

theorem ideal_index_bound_of_asymptotic (hd : Module.finrank K L = 3)
    (R : Finset (FinitePrime K)) (f : IntegralContent K → G) (hf1 : f 1 = 1)
    (hf : ∀ v, v ∉ R → ∀ I, Away R I → f (prime v * I) = f (prime v)*f I)
    (hg : ∀ g : G, g^3 = 1)
    (hsplit : ∀ v, v ∉ R → (primesAbove (K:=L) v).card = 3 → f (prime v) = 1)
    (he : ∀ w : FinitePrime L, underPrime K w ∉ R → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hcount : ∃ b a C : ℝ, a < 1 ∧ 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ i,
      |(classCount R f i X : ℝ) - b*X| ≤ C*X^a) :
    Fintype.card G ≤ 3 := by
  apply ideal_index_bound hd R f hf1 hf hg hsplit he
  obtain ⟨b,a,C,ha,hC,hcount⟩ := hcount
  refine ⟨a,C+C,ha,add_nonneg hC hC,?_⟩
  intro X hX i
  rw [add_mul]
  exact (abs_sub_le _ (b*X) _).trans (add_le_add (hcount X hX i)
    (by rw [abs_sub_comm]; exact hcount X hX 1))

end Index
end SelmerRank.CubicIdealSeries
