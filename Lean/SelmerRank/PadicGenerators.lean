import SelmerRank.PrimaryTower

set_option autoImplicit false
noncomputable section
open Filter
open scoped Classical Topology

namespace SelmerRank
variable (p : ℕ) [Fact p.Prime]

def padicGenerator (a : ℕ) : PadicDivisible p := padicDivision p a 1

theorem padicDivisible_primary (x : PadicDivisible p) : ∃ a : ℕ, p^a • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    have ht : Tendsto (fun a : ℕ => ‖(p:ℚ_[p])^a*x‖) atTop (𝓝 0) := by
      simp_rw [norm_mul,norm_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p:ℚ_[p])) Padic.norm_p_lt_one).mul_const ‖x‖
    obtain ⟨a,ha⟩ := (ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))).exists
    refine ⟨a,?_⟩
    change p^a • (QuotientAddGroup.mk' (padicIntegerMap p).range x) = 0
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨⟨(p:ℚ_[p])^a*x,ha.le⟩,?_⟩
    change (p:ℚ_[p])^a*x = p^a • x
    rw [nsmul_eq_mul,Nat.cast_pow]

theorem padicGenerator_down (a b : ℕ) : p^b • padicGenerator p (a+b) = padicGenerator p a := by
  unfold padicGenerator padicDivision
  change p^b • (QuotientAddGroup.mk' (padicIntegerMap p).range (((1:ℤ_[p]):ℚ_[p])/(p:ℚ_[p])^(a+b))) =
    (QuotientAddGroup.mk' (padicIntegerMap p).range (((1:ℤ_[p]):ℚ_[p])/(p:ℚ_[p])^a))
  rw [← map_nsmul,nsmul_eq_mul,Nat.cast_pow,pow_add]
  congr 1
  push_cast
  have hp : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp [pow_ne_zero _ hp]

theorem padicDivision_natCast (a n : ℕ) :
    padicDivision p a (n:ℤ_[p]) = n • padicGenerator p a := by
  rw [padicGenerator,← map_nsmul,nsmul_eq_mul,mul_one]

theorem padicGenerator_nsmul_zero_iff (a n : ℕ) :
    n • padicGenerator p a = 0 ↔ p^a ∣ n := by
  rw [← padicDivision_natCast]
  change (padicDivisionToTorsion p a (n:ℤ_[p])).val = (0 : killedSubgroup (PadicDivisible p) (p^a)).val ↔ p^a ∣ n
  rw [Subtype.val_inj]
  rw [← AddMonoidHom.mem_ker,padicDivision_ker,AddMonoidHom.mem_ker]
  change PadicInt.toZModPow (p:=p) a (n:ℤ_[p]) = 0 ↔ p^a ∣ n
  rw [map_natCast]
  exact ZMod.natCast_eq_zero_iff n (p^a)

theorem padicGenerator_order (a : ℕ) : addOrderOf (padicGenerator p a) = p^a := by
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_of_nsmul_eq_zero ((padicGenerator_nsmul_zero_iff p a (p^a)).mpr dvd_rfl)
  · exact (padicGenerator_nsmul_zero_iff p a _).mp (addOrderOf_nsmul_eq_zero _)

theorem padicDivisible_repr (x : PadicDivisible p) : ∃ a n : ℕ, n • padicGenerator p a = x := by
  obtain ⟨a,ha⟩ := padicDivisible_primary p x
  let x' : killedSubgroup (PadicDivisible p) (p^a) := ⟨x,ha⟩
  obtain ⟨z,hz⟩ := padicDivision_surjective p a x'
  let n := (PadicInt.toZModPow (p:=p) a z).val
  have hres : PadicInt.toZModPow (p:=p) a (n:ℤ_[p]) = PadicInt.toZModPow (p:=p) a z := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have he : padicDivisionToTorsion p a (n:ℤ_[p]) = padicDivisionToTorsion p a z := by
    apply sub_eq_zero.mp
    rw [← map_sub,← AddMonoidHom.mem_ker,padicDivision_ker,AddMonoidHom.mem_ker]
    change PadicInt.toZModPow (p:=p) a ((n:ℤ_[p])-z) = 0
    rw [map_sub,hres,sub_self]
  refine ⟨a,n,?_⟩
  rw [← padicDivision_natCast]
  exact congrArg Subtype.val (he.trans hz)

end SelmerRank
