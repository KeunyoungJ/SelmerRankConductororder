import SelmerRank.QuarticGeneralKummerMass
import SelmerRank.WildDensity

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Matrix WeierstrassCurve
open scoped Classical MatrixGroups BigOperators ENNReal

namespace SelmerRank

/-- Arthur Mattuck, Abelian Varieties over P-Adic Ground Fields,
Ann. of Math. (2) 62 (1955), 92–119, Theorem 7, p. 114,
https://www.jstor.org/stable/2007101. Specialize to dimension one over
the locally compact characteristic-zero completion at v and forget
the analytic and topological structure of the subgroup isomorphism. -/
def MattuckInput (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (v : FinitePrime K), CharZero (LocalField v) → CompleteSpace (LocalField v) →
    LocallyCompactSpace (LocalField v) → ∀ (W : WeierstrassCurve (LocalField v)) (_ : W.IsElliptic),
    ∃ U : AddSubgroup W.toAffine.Point,
      Finite (W.toAffine.Point ⧸ U) ∧ Nonempty (U ≃+ LocalIntegers v)

variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem MattuckInput.subgroup (hM : MattuckInput K)
    (W : WeierstrassCurve (LocalField v)) [W.IsElliptic] :
    ∃ U : AddSubgroup W.toAffine.Point,
      Finite (W.toAffine.Point ⧸ U) ∧ Nonempty (U ≃+ LocalIntegers v) := by
  have ho : IsOpen (LocalIntegers v : Set (LocalField v)) := Valued.isOpen_valuationSubring (LocalField v)
  have hc : LocallyCompactSpace (LocalField v) :=
    (localRing_isCompact v).locallyCompactSpace_of_mem_nhds_of_addGroup
      (ho.mem_nhds (show (0:LocalField v) ∈ LocalIntegers v from zero_mem _))
  exact hM v (charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective)
    inferInstance hc W inferInstance

theorem localResidueIdeal_order_iff_dvd (a : LocalIntegers v) (ha : a ≠ 0)
    (x : LocalIntegers v) :
    x ∈ localResidueIdeal v (localNatOrder v a) ↔ a ∣ x := by
  rw [mem_localResidueIdeal,← localNatOrder_val v a ha]
  constructor
  · intro hx
    have h₀ : (a:LocalField v) ≠ 0 := fun h => ha (Subtype.ext h)
    have hdiv : localValuation v ((x:LocalField v)/(a:LocalField v)) ≤ 1 := by
      rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr h₀)]
      exact hx
    exact ⟨⟨(x:LocalField v)/(a:LocalField v),hdiv⟩,
      Subtype.ext (mul_div_cancel₀ (x:LocalField v) h₀).symm⟩
  · rintro ⟨y,rfl⟩
    change localValuation v ((a:LocalField v)*(y:LocalField v)) ≤ _
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le y.property

/-- The quotient by multiplication by m in the actual valuation ring. -/
theorem localIntegers_nsmul_index (m : ℕ) (hm : m ≠ 0) :
    (nsmulAddMonoidHom (α := LocalIntegers v) m).range.index =
      v.asIdeal.absNorm ^ localNatOrder v m := by
  let I := localResidueIdeal v (localNatOrder v m)
  let π := (Ideal.Quotient.mk I).toAddMonoidHom
  have hs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hk : (nsmulAddMonoidHom (α := LocalIntegers v) m).range = π.ker := by
    ext x
    change (∃ y : LocalIntegers v, m • y = x) ↔ Ideal.Quotient.mk I x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,localResidueIdeal_order_iff_dvd v m (localNatCast_ne_zero v hm)]
    simp only [nsmul_eq_mul,dvd_def,eq_comm]
  rw [hk,AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hs).toEquiv]
  exact localResidueQuotient_card v _

variable {G : Type} [AddCommGroup G] (U : AddSubgroup G)

theorem localIntegers_subgroup_relIndex (e : U ≃+ LocalIntegers v) (m : ℕ) (hm : m ≠ 0) :
    (U.map (nsmulAddMonoidHom m)).relIndex U = v.asIdeal.absNorm ^ localNatOrder v m := by
  rw [AddSubgroup.relIndex,AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range,
    ← AddSubgroup.index_map_equiv _ e,AddEquiv.map_range_nsmulAddMonoidHom]
  exact localIntegers_nsmul_index v m hm

theorem localIntegers_subgroup_nsmul_injective (e : U ≃+ LocalIntegers v)
    (m : ℕ) (hm : m ≠ 0) : Function.Injective (nsmulAddMonoidHom (α := U) m) := by
  intro x y he
  change m • x = m • y at he
  have h := congrArg e he
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at h
  exact e.injective (mul_left_cancel₀ (localNatCast_ne_zero v hm) h)

theorem localIntegers_subgroup_ker (e : U ≃+ LocalIntegers v) (m : ℕ) (hm : m ≠ 0) :
    U ⊓ (nsmulAddMonoidHom (α := G) m).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  let y : U := ⟨x,hx.1⟩
  have h : nsmulAddMonoidHom m y = 0 := Subtype.ext hx.2
  exact congrArg Subtype.val (localIntegers_subgroup_nsmul_injective v U e m hm
    (h.trans (map_zero _).symm))

theorem mattuck_division_card (hM : MattuckInput K) (W : WeierstrassCurve (LocalField v))
    [W.IsElliptic] (m : ℕ) (hm : m ≠ 0) :
    Finite (DivisionQuotient W.toAffine.Point m) ∧
      Nat.card (DivisionQuotient W.toAffine.Point m) =
        Nat.card {P : W.toAffine.Point // m • P = 0} * v.asIdeal.absNorm ^ localNatOrder v m := by
  obtain ⟨U,hu,⟨e⟩⟩ := hM.subgroup v W
  let f := nsmulAddMonoidHom (α := W.toAffine.Point) m
  have hi : U.index ≠ 0 := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne'
  have hk : U ⊓ f.ker = ⊥ := localIntegers_subgroup_ker v U e m hm
  have ht : Nat.card f.ker ≠ 0 := by
    have h := AddSubgroup.relIndex_mul_index (show U ≤ U ⊔ f.ker from le_sup_left)
    rw [AddSubgroup.relIndex_sup_left,← AddSubgroup.inf_relIndex_right U f.ker,
      hk,AddSubgroup.relIndex_bot_left] at h
    exact left_ne_zero_of_mul (h.trans_ne hi)
  have hn : v.asIdeal.absNorm ≠ 0 := by
    have hp := primeNorm_pos v
    unfold primeNorm at hp
    exact_mod_cast hp.ne'
  have hc : Nat.card (DivisionQuotient W.toAffine.Point m) =
      Nat.card f.ker * v.asIdeal.absNorm ^ localNatOrder v m := by
    rw [← localIntegers_subgroup_relIndex v U e m hm]
    refine (AddSubgroup.index_eq_card f.range).symm.trans (range_index_of_injective_subgroup f U hi hk ?_)
    rintro _ ⟨x,hx,rfl⟩
    exact U.nsmul_mem hx m
  exact ⟨Nat.finite_of_card_ne_zero (hc.trans_ne (mul_ne_zero ht (pow_ne_zero _ hn))),hc⟩

namespace QuarticPoint

local instance mattuckCharZero : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem solubleOrbit_mass_finitePlace (hM : MattuckInput K)
    (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic] :
    Finite (SolubleOrbit W) ∧
      (∑ᶠ o : SolubleOrbit W,
        (1:ℝ)/Nat.card (MulAction.stabilizer (PGL(Fin 2,LocalField v))ᵐᵒᵖ o.out.val.val)) =
        primeNorm v ^ localNatOrder v 2 := by
  obtain ⟨U,hu,⟨e⟩⟩ := hM.subgroup v W
  have hi : U.index ≠ 0 := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos.ne'
  have hr : (U.map (nsmulAddMonoidHom 2)).relIndex U = v.asIdeal.absNorm ^ localNatOrder v 2 :=
    localIntegers_subgroup_relIndex v U e 2 (by decide)
  have hd : (U.map (nsmulAddMonoidHom 2)).relIndex U ≠ 0 := by
    rw [hr]
    apply pow_ne_zero
    have hp := primeNorm_pos v
    unfold primeNorm at hp
    exact_mod_cast hp.ne'
  obtain ⟨hfin,h⟩ := solubleOrbit_mass_of_subgroup W U hi
    (localIntegers_subgroup_ker v U e 2 (by decide)) hd
  rw [hr,Nat.cast_pow] at h
  exact ⟨Finite.of_equiv _ (solubleOrbitEquiv W).symm,h⟩

theorem solubleOrbit_mass_finitePlace_ennreal (hM : MattuckInput K)
    (W : WeierstrassCurve (LocalField v)) [W.IsShortNF] [W.IsElliptic] :
    (∑' o : SolubleOrbit W,
      (Nat.card (MulAction.stabilizer (PGL(Fin 2,LocalField v))ᵐᵒᵖ o.out.val.val):ℝ≥0∞)⁻¹) =
      ENNReal.ofReal (primeNorm v ^ localNatOrder v 2) := by
  obtain ⟨hfin,h⟩ := solubleOrbit_mass_finitePlace v hM W
  let : Fintype (SolubleOrbit W) := Fintype.ofFinite _
  rw [←h,finsum_eq_sum_of_fintype,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_congr rfl
  intro o _
  let T := MulAction.stabilizer (PGL(Fin 2,LocalField v))ᵐᵒᵖ o.out.val.val
  let : Finite T := (quarticProjectiveStabilizer_bound _ o.out.val.property.2.2).1
  have hpos : (0:ℝ) < Nat.card T := by exact_mod_cast Nat.card_pos (α:=T)
  rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]

end QuarticPoint
end SelmerRank
