import SelmerRank.CubicWeilFinite

/-! Euler factor and free row volume in the rank n to rank n+1
unfolding. For n≥1 the inverse norm series is absolutely convergent. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Module.Free Set Filter
open scoped Classical NumberField nonZeroDivisors ENNReal Topology
namespace SelmerRank.HigherWeilFinite
open CubicWeilFinite
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def order (a : LocalExponentList K) (v : FinitePrime K) : ℕ :=
  if h : v ∈ a.1 then a.2 ⟨v,h⟩ + 1 else 0

private theorem support_order (a : LocalExponentList K) (v : FinitePrime K) :
    v ∈ a.1 ↔ 0 < order a v := by
  by_cases hv : v ∈ a.1 <;> simp [order,hv]

private theorem order_cofinite (a : LocalExponentList K) :
    ∀ᶠ v in cofinite, order a v = 0 := by
  have h : ∀ᶠ v in cofinite, v ∉ a.1 := eventually_cofinite.mpr
    (by convert a.1.finite_toSet using 1; ext v; simp)
  exact h.mono fun v hv => by simp [order,hv]

private def integral (a : LocalExponentList K) : IntegralContent K :=
  integralIdealOfOrders (order a) (order_cofinite a)

private theorem integral_count (a : LocalExponentList K) (v : FinitePrime K) :
    contentAt (integral a) v = (order a v:ℤ) :=
  idealOfOrders_count _ (order_cofinite a) v

private theorem integral_bijective :
    Function.Bijective (integral (K:=K)) := by
  constructor
  · intro a b h
    have he (v : FinitePrime K) : order a v = order b v := by
      have h' := congrArg (fun J : IntegralContent K => contentAt J v) h
      rw [integral_count,integral_count] at h'
      exact_mod_cast h'
    have hS : a.1 = b.1 := by
      ext v
      rw [support_order,support_order,he]
    rcases a with ⟨S,f⟩
    rcases b with ⟨T,g⟩
    dsimp at hS
    subst T
    congr 1
    funext v
    simpa [order,v.property] using he v.val
  · intro J
    let S := (eventually_cofinite.mp (contentAt_cofinite J)).toFinset
    let a : LocalExponentList K := ⟨S,fun v => (contentAt J v.val).toNat-1⟩
    refine ⟨a,first_injective (Units.ext (fractionalIdeal_eq_of_counts
      (first (integral a)).ne_zero (first J).ne_zero ?_))⟩
    intro v
    rw [first_count,first_count,integral_count]
    have hS : v ∈ S ↔ contentAt J v ≠ 0 :=
      (eventually_cofinite.mp (contentAt_cofinite J)).mem_toFinset
    have h := contentAt_nonneg J v
    by_cases hv : v ∈ S
    · have hu := hS.mp hv
      simp only [order,a,dite_eq_left hv]
      omega
    · have hz := not_ne_iff.mp (mt hS.mpr hv)
      simp [order,a,hv,hz]

private theorem first_norm_pow (a : LocalExponentList K) :
    norm (first (integral a)) ^ (n+1) =
      ∏ v : a.1, ((primeNorm v.val ^ (n+1))⁻¹) ^ (a.2 v + 1) := by
  rw [first_norm]
  unfold integral integralIdealOfOrders
  rw [idealOfOrders_norm _ (order_cofinite a),
    orderProduct_eq_prod _ a.1 (by intro v hv; simp [order,hv]),
    ← Finset.prod_attach,← Finset.prod_inv_distrib,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro v _
  rw [zpow_natCast,show order a v.val = a.2 v+1 by simp [order,v.property],
    inv_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]


theorem norm_power_summable (hn : 1 ≤ n) :
    Summable fun J : IntegralContent K => norm (first J) ^ (n+1) := by
  let ι (J : IntegralContent K) : NonzeroIntegralIdeal K :=
    ⟨J.val,nonZeroDivisors.ne_zero J.property⟩
  have hi : Function.Injective ι :=
    fun _ _ h => Subtype.ext (congrArg (fun I : NonzeroIntegralIdeal K => I.val) h)
  refine Summable.of_nonneg_of_le (fun J => (pow_pos (norm_pos _) _).le) ?_
    (integralIdeal_invNormSq_summable.comp_injective hi)
  intro J
  change _ ≤ 1/(J.val.absNorm:ℝ)^2
  rw [first_norm,inv_pow,one_div]
  have h : (1:ℝ) ≤ J.val.absNorm := by
    exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors J)
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ h (by omega))

/-- All positive local exponents occur independently, including arbitrary powers
at the primes dividing the discriminant. -/
theorem norm_power_euler (hn : 1 ≤ n) :
    HasProd (fun v : FinitePrime K => (1 - (primeNorm v ^ (n+1))⁻¹)⁻¹)
      (∑' J : IntegralContent K, norm (first J) ^ (n+1)) := by
  let e := Equiv.ofBijective (integral (K:=K)) integral_bijective
  let r (v : FinitePrime K) : ℝ := (primeNorm v ^ (n+1))⁻¹
  let f (v : FinitePrime K) (j : ℕ) := r v ^ (j+1)
  let F (a : LocalExponentList K) := ∏ v : a.1, f v.val (a.2 v)
  have hr0 (v : FinitePrime K) : 0 ≤ r v :=
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (primeNorm_gt_one v).le) _)
  have hr (v : FinitePrime K) : |r v| < 1 := by
    rw [abs_of_nonneg (hr0 v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (primeNorm_gt_one v) (by omega))
  have hh : HasSum F (∑' J : IntegralContent K, norm (first J) ^ (n+1)) := by
    apply ((e.hasSum_iff.mpr (norm_power_summable hn).hasSum)).congr_fun
    intro a
    exact (first_norm_pow (n:=n) a).symm
  have h (S : Finset (FinitePrime K)) :
      HasSum (fun a : S → ℕ => F ⟨S,a⟩) (∏ v ∈ S, ∑' j, f v j) := by
    rw [← Finset.prod_attach S (fun v => ∑' j, f v j)]
    apply hasSum_pi_product (fun v : S => f v.val)
    · intro v
      simpa only [f,pow_succ] using
        (summable_geometric_of_abs_lt_one (hr v.val)).mul_right (r v.val)
    · intro v j
      exact pow_nonneg (hr0 v.val) _
  have he := hasProd_one_add_of_hasSum_prod (f:=fun v => ∑' j, f v j) (hh.sigma h)
  refine he.congr_fun ?_
  intro v
  change (1 - r v)⁻¹ = 1 + (∑' j, f v j)
  simp only [f,pow_succ,tsum_mul_right,tsum_geometric_of_abs_lt_one (hr v)]
  have hn : 1-r v ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (hr v))).ne'
  field_simp
  ring


def localProduct (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  ∏' v : FinitePrime K, specialLinearFactor (primeNorm v) n

def markedWeight (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  ∑' J : IntegralContent K, ENNReal.ofReal (norm (first J) ^ n)

theorem weight_finite (hn : 1 ≤ n) : markedWeight K (n+1) ≠ ⊤ := by
  unfold markedWeight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => (pow_pos (norm_pos _) _).le) (norm_power_summable hn)]
  exact ENNReal.ofReal_ne_top

theorem factor_succ (q : ℝ) (hn : 2 ≤ n) :
    specialLinearFactor q (n+1) =
      specialLinearFactor q n * (1 - (q ^ (n+1))⁻¹) := by
  unfold specialLinearFactor
  rw [show n+1-1=n-1+1 by omega,Finset.prod_range_succ,show n-1+2=n+1 by omega,one_div]

theorem product (hn : 2 ≤ n) :
    HasProd (fun v : FinitePrime K => specialLinearFactor (primeNorm v) n) (localProduct K n) ∧
      0 < localProduct K n := by
  induction n, hn using Nat.le_induction with
  | base => exact representationGoodFactor_product 2
  | succ n hn ih =>
    have he := norm_power_euler (K:=K) (n:=n) (by omega)
    have hp : 0 < ∑' J : IntegralContent K, norm (first J) ^ (n+1) :=
      (norm_power_summable (n:=n) (by omega)).tsum_pos (fun _ => (pow_pos (norm_pos _) _).le)
        1 (pow_pos (norm_pos _) _)
    have hh : HasProd (fun v : FinitePrime K => specialLinearFactor (primeNorm v) (n+1))
        (localProduct K n * (∑' J : IntegralContent K, norm (first J) ^ (n+1))⁻¹) := by
      refine (ih.1.mul (he.inv₀ hp.ne')).congr_fun ?_
      intro v
      rw [factor_succ _ hn,inv_inv]
    rw [localProduct,hh.tprod_eq]
    exact ⟨hh,mul_pos ih.2 (inv_pos.mpr hp)⟩

theorem finite_cancel (hn : 2 ≤ n) :
    ENNReal.ofReal (localProduct K (n+1)) * markedWeight K (n+1) =
      ENNReal.ofReal (localProduct K n) := by
  have h := (product (K:=K) (n:=n+1) (by omega)).1.mul (norm_power_euler (n:=n) (by omega))
  have he : localProduct K (n+1) * (∑' J : IntegralContent K, norm (first J) ^ (n+1)) =
      localProduct K n := by
    refine h.unique ((product hn).1.congr_fun ?_)
    intro v
    have hz : 1 - (primeNorm v ^ (n+1))⁻¹ ≠ 0 :=
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (primeNorm_gt_one v) (by omega)))).ne'
    rw [factor_succ _ hn,mul_assoc,mul_inv_cancel₀ hz,mul_one]
  unfold markedWeight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => (pow_pos (norm_pos _) _).le) (norm_power_summable (by omega)),
    ← ENNReal.ofReal_mul (product (n:=n+1) (by omega)).2.le,he]

def rowDomain (I : IdealUnit K) (L : Fin n → IdealUnit K) : Set (Fin n → mixedSpace K) :=
  univ.pi (fun i => ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (I/L i)))

theorem rowDomain_measurable (I : IdealUnit K) (L : Fin n → IdealUnit K) :
    MeasurableSet (rowDomain I L) :=
  MeasurableSet.univ_pi (fun _ => ZSpan.fundamentalDomain_measurableSet _)

private theorem exists_unique_add (I : IdealUnit K) (x : mixedSpace K) :
    ∃! r : K, r ∈ I.val ∧ mixedEmbedding K r + x ∈
      ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I) := by
  obtain ⟨v,hv,huniq⟩ :=
    ZSpan.exist_unique_vadd_mem_fundamentalDomain (fractionalIdealLatticeBasis K I) x
  have hv' : (v : mixedSpace K) ∈ idealLattice K I := by
    rw [← span_idealLatticeBasis]
    exact v.property
  obtain ⟨r,hr,he⟩ := (mem_idealLattice K I).mp hv'
  refine ⟨r,⟨hr,by rw [he]; exact hv⟩,?_⟩
  rintro s ⟨hs,h⟩
  let w : Submodule.span ℤ (range (fractionalIdealLatticeBasis K I)) :=
    ⟨mixedEmbedding K s,by rw [span_idealLatticeBasis,mem_idealLattice]; exact ⟨s,hs,rfl⟩⟩
  apply mixedEmbedding_injective K
  rw [he]
  exact congrArg Subtype.val (huniq w h)

/-- Exact pointwise reduction of the row by rational shears, including boundaries. -/
theorem rowDomain_exact (I : IdealUnit K) (L : Fin n → IdealUnit K) (x : Fin n → mixedSpace K) :
    ∃! r : Fin n → K, (∀ i, r i ∈ (I/L i).val) ∧
      (fun i => mixedEmbedding K (r i) + x i) ∈ rowDomain I L := by
  have h := fun i => exists_unique_add (I/L i) (x i)
  choose r hr using fun i => (h i).exists
  refine ⟨r,⟨fun i => (hr i).1,fun i _ => (hr i).2⟩,?_⟩
  rintro s ⟨hs,h'⟩
  exact funext fun i => (h i).unique ⟨hs i,h' i (mem_univ i)⟩ (hr i)

private theorem measure_one_domain (I : IdealUnit K) :
    volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I)) =
      ENNReal.ofReal (norm I * ZLattice.covolume (mixedEmbedding.integerLattice K)) := by
  rw [CubicWeilFinite.norm,← idealLattice_covolume, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (fundamentalDomain_idealLattice K I),ofReal_measureReal
      (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]

theorem rowDomain_volume (I : IdealUnit K) (L : Fin n → IdealUnit K) :
    volume (rowDomain I L) = ENNReal.ofReal
      (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ n * norm I ^ n / ∏ i, norm (L i)) := by
  rw [rowDomain,volume_pi_pi]
  simp_rw [measure_one_domain,CubicWeilFinite.norm_div]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (mul_pos
    (div_pos (norm_pos I) (norm_pos (L i))) integerLattice_covolume_pos).le)]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  ring


/-- Product of the row volume, the reciprocal determinant from the
first-column measure and the scaling Jacobian of the column. -/
theorem rowDomain_cancel (I : IdealUnit K) (L : Fin n → IdealUnit K) {D : ℝ} (hD : 0 < D) :
    volume (rowDomain I L) * ENNReal.ofReal D⁻¹ *
      ENNReal.ofReal ((norm I * ∏ i, norm (L i)) *
        ZLattice.covolume (mixedEmbedding.integerLattice K) ^ (n+1) * D) =
      ENNReal.ofReal (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ (2*n+1)) *
        ENNReal.ofReal (norm I ^ (n+1)) := by
  have hc := integerLattice_covolume_pos (K:=K)
  have hi := norm_pos I
  have hL : 0 < ∏ i, norm (L i) := Finset.prod_pos (fun _ _ => norm_pos _)
  rw [rowDomain_volume,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  rw [show 2*n+1 = n+(n+1) by omega,pow_add]
  ring

end SelmerRank.HigherWeilFinite
