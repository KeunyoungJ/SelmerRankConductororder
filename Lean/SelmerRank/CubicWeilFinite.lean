import SelmerRank.SieveIndices
import SelmerRank.FractionalResidue
import SelmerRank.IdealCovolume
import SelmerRank.RepresentationEulerFactors
import SelmerRank.IntegralIdealNormCount
import SelmerRank.PlaceHeight

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
open NumberField NumberField.mixedEmbedding MeasureTheory Module Module.Free Set Filter
open scoped Classical NumberField nonZeroDivisors ENNReal Topology

namespace SelmerRank.CubicWeilFinite

variable {K : Type} [Field K] [NumberField K]

abbrev IdealUnit (K : Type) [Field K] [NumberField K] := (NFFractionalIdeal K)ˣ

def norm (I : IdealUnit K) : ℝ := FractionalIdeal.absNorm I.val

theorem norm_pos (I : IdealUnit K) : 0 < norm I := by
  have h := ZLattice.covolume_pos (idealLattice K I) volume
  rw [idealLattice_covolume] at h
  exact pos_of_mul_pos_left h integerLattice_covolume_pos.le

theorem norm_div (I L : IdealUnit K) : norm (I/L) = norm I / norm L := by
  rw [norm,Units.val_div_eq_div_val,map_div₀,Rat.cast_div]
  rfl

def first (J : IntegralContent K) : IdealUnit K := (FractionalIdeal.mk0 K J)⁻¹

theorem first_norm (J : IntegralContent K) : norm (first J) = (J.val.absNorm : ℝ)⁻¹ := by
  rw [first,norm,Units.val_inv_eq_inv_val,map_inv₀,FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_absNorm,Rat.cast_inv,Rat.cast_natCast]

theorem first_count (J : IntegralContent K) (v : FinitePrime K) :
    FractionalIdeal.count K v (first J).val = -contentAt J v := by
  rw [first,Units.val_inv_eq_inv_val,FractionalIdeal.count_inv,FractionalIdeal.coe_mk0]
  rfl

theorem first_injective : Function.Injective (first (K:=K)) := by
  intro J J' h
  apply Subtype.ext
  apply FractionalIdeal.coeIdeal_injective' (S := (𝓞 K)⁰) (P := K) le_rfl
  exact congrArg Units.val (inv_inj.mp h)

theorem one_mem_first (J : IntegralContent K) : (1:K) ∈ (first J).val := by
  rw [fractionalIdeal_mem_iff_orders _ (first J).ne_zero]
  right
  intro v
  rw [first_count,coeffOrder_one]
  exact neg_nonpos.mpr (contentAt_nonneg J v)

/-- The first-coordinate lattice of an integral marked basis vector is indexed
by a unique nonzero integral ideal, including when the vector is imprimitive. -/
theorem first_exact (I : IdealUnit K) :
    (1 : K) ∈ I.val ↔ ∃! J : IntegralContent K, first J = I := by
  constructor
  · intro h
    let f (v : FinitePrime K) := (-FractionalIdeal.count K v I.val).toNat
    have hf : ∀ᶠ v in cofinite, f v = 0 :=
      (FractionalIdeal.finite_factors I.val).mono fun v hv => by simp [f,hv]
    let J := integralIdealOfOrders f hf
    have hJ : first J = I := by
      apply Units.ext
      apply fractionalIdeal_eq_of_counts (first J).ne_zero I.ne_zero
      intro v
      have he := ((fractionalIdeal_mem_iff_orders _ I.ne_zero _).mp h).resolve_left one_ne_zero v
      rw [coeffOrder_one] at he
      rw [first_count,show contentAt J v = (f v:ℤ) from idealOfOrders_count f hf v]
      unfold f
      omega
    exact ⟨J,hJ,fun J' hJ' => first_injective (hJ'.trans hJ.symm)⟩
  · rintro ⟨J,rfl,_⟩
    exact one_mem_first J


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
    norm (first (integral a)) ^ 3 =
      ∏ v : a.1, ((primeNorm v.val ^ 3)⁻¹) ^ (a.2 v + 1) := by
  rw [first_norm]
  unfold integral integralIdealOfOrders
  rw [idealOfOrders_norm _ (order_cofinite a),
    orderProduct_eq_prod _ a.1 (by intro v hv; simp [order,hv]),
    ← Finset.prod_attach,← Finset.prod_inv_distrib,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro v _
  rw [zpow_natCast,show order a v.val = a.2 v+1 by simp [order,v.property],
    inv_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm]


theorem norm_cube_summable :
    Summable fun J : IntegralContent K => norm (first J) ^ 3 := by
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
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ h (by decide))

/-- All positive local exponents occur independently, including arbitrary powers
at the primes dividing the discriminant. -/
theorem norm_cube_euler :
    HasProd (fun v : FinitePrime K => (1 - (primeNorm v ^ 3)⁻¹)⁻¹)
      (∑' J : IntegralContent K, norm (first J) ^ 3) := by
  let e := Equiv.ofBijective (integral (K:=K)) integral_bijective
  let r (v : FinitePrime K) : ℝ := (primeNorm v ^ 3)⁻¹
  let f (v : FinitePrime K) (j : ℕ) := r v ^ (j+1)
  let F (a : LocalExponentList K) := ∏ v : a.1, f v.val (a.2 v)
  have hr0 (v : FinitePrime K) : 0 ≤ r v :=
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (primeNorm_gt_one v).le) _)
  have hr (v : FinitePrime K) : |r v| < 1 := by
    rw [abs_of_nonneg (hr0 v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (primeNorm_gt_one v) (by decide))
  have hh : HasSum F (∑' J : IntegralContent K, norm (first J) ^ 3) := by
    apply ((e.hasSum_iff.mpr norm_cube_summable.hasSum)).congr_fun
    intro a
    exact (first_norm_pow a).symm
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

theorem finite_cancel :
    (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 3) *
      (∑' J : IntegralContent K, norm (first J) ^ 3) =
      ∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 2 := by
  have h := (representationGoodFactor_product (K:=K) 3).1.mul norm_cube_euler
  refine HasProd.unique h ((representationGoodFactor_product (K:=K) 2).1.congr_fun ?_)
  intro v
  have hn : 1 - (primeNorm v ^ 3)⁻¹ ≠ 0 :=
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (primeNorm_gt_one v) (by decide)))).ne'
  simp [representationGoodFactor,specialLinearFactor,Finset.prod_range_succ,one_div,hn]

theorem finite_cancel_ennreal :
    ENNReal.ofReal (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 3) *
      (∑' J : IntegralContent K, ENNReal.ofReal (norm (first J) ^ 3)) =
      ENNReal.ofReal (∏' v : FinitePrime K, representationGoodFactor (primeNorm v) 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun J => (pow_pos (norm_pos _) _).le)
    norm_cube_summable,← ENNReal.ofReal_mul (representationGoodFactor_product 3).2.le,finite_cancel]


/-- The lower two entries of the marked lattice. -/
abbrev Lower (K : Type) [Field K] [NumberField K] := Fin 2 → IdealUnit K

def rowDomain (I : IdealUnit K) (L : Lower K) : Set (Fin 2 → mixedSpace K) :=
  univ.pi (fun i => ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K (I/L i)))

theorem rowDomain_measurable (I : IdealUnit K) (L : Lower K) :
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
theorem rowDomain_exact (I : IdealUnit K) (L : Lower K) (x : Fin 2 → mixedSpace K) :
    ∃! r : Fin 2 → K, (∀ i, r i ∈ (I/L i).val) ∧
      (fun i => mixedEmbedding K (r i) + x i) ∈ rowDomain I L := by
  have h := fun i => exists_unique_add (I/L i) (x i)
  choose r hr using fun i => (h i).exists
  refine ⟨r,⟨fun i => (hr i).1,fun i _ => (hr i).2⟩,?_⟩
  rintro s ⟨hs,h'⟩
  exact funext fun i => (h i).unique ⟨hs i,h' i (mem_univ i)⟩ (hr i)

private theorem measure_one_domain (I : IdealUnit K) :
    volume (ZSpan.fundamentalDomain (fractionalIdealLatticeBasis K I)) =
      ENNReal.ofReal (norm I * ZLattice.covolume (mixedEmbedding.integerLattice K)) := by
  rw [norm,← idealLattice_covolume, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (fundamentalDomain_idealLattice K I),ofReal_measureReal
      (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]

theorem rowDomain_volume (I : IdealUnit K) (L : Lower K) :
    volume (rowDomain I L) = ENNReal.ofReal
      (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ 2 * norm I ^ 2 / ∏ i, norm (L i)) := by
  rw [rowDomain,volume_pi_pi,Fin.prod_univ_two,Fin.prod_univ_two,measure_one_domain,
    measure_one_domain,← ENNReal.ofReal_mul
      (mul_pos (norm_pos _) integerLattice_covolume_pos).le,norm_div,norm_div]
  congr 1
  have h₀ := norm_pos (L 0)
  have h₁ := norm_pos (L 1)
  field_simp


/-- Product of the row volume, the reciprocal determinant from the
first-column measure and the scaling Jacobian of the column. -/
theorem rowDomain_cancel (I : IdealUnit K) (L : Lower K) {D : ℝ} (hD : 0 < D) :
    volume (rowDomain I L) * ENNReal.ofReal D⁻¹ *
      ENNReal.ofReal ((norm I * ∏ i, norm (L i)) *
        ZLattice.covolume (mixedEmbedding.integerLattice K) ^ 3 * D) =
      ENNReal.ofReal (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ 5) *
        ENNReal.ofReal (norm I ^ 3) := by
  have hc := integerLattice_covolume_pos (K:=K)
  have hL : 0 < ∏ i, norm (L i) := Finset.prod_pos (fun _ _ => norm_pos _)
  rw [rowDomain_volume,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end SelmerRank.CubicWeilFinite
