import SelmerRank.QuarticLocalAdmissible
import SelmerRank.QuarticFiniteAdeles
import SelmerRank.QuarticLocalSolubility
import SelmerRank.QuarticRootNormalization
import SelmerRank.QuarticDiscSupport
import SelmerRank.QuarticPrecision

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

local instance localFactorsCharZero (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective

theorem quarticAdelicModel_eventually_integral (f : BinaryQuartic K) :
    ∀ᶠ v : FinitePrime K in cofinite,(quarticAdelicModel f v).IsLocalIntegral v := by
  have h : ∀ᶠ v : FinitePrime K in cofinite,∀ i : Fin 5,coeffOrder v (f.coeffs i)=0 :=
    Filter.eventually_all.mpr (fun i=>coeffOrder_cofinite (f.coeffs i))
  filter_upwards [h] with v hv
  apply (quarticIntegral_iff_coeffs v _).mpr
  intro i
  have he : (quarticAdelicModel f v).coeffs i=algebraMap K (LocalField v) (f.coeffs i) := by
    fin_cases i <;> rfl
  rw [he]
  exact localValuation_algebraMap_le_one v _ (by rw [hv])

theorem quarticAdelicLocal_good (f : BinaryQuartic K) (hd : f.discInvariant≠0) :
    ∀ᶠ v : FinitePrime K in cofinite,
      (quarticAdelicModel f v).IsLocalIntegral v ∧
        Nat.card (LocalQuarticAdmissible v (quarticAdelicModel f v))=1 := by
  filter_upwards [quarticAdelicModel_eventually_integral f,coeffOrder_cofinite f.discInvariant] with v hf hv
  refine ⟨hf,?_⟩
  rw [localQuarticAdmissible_card]
  apply admissibleQuarticCosets_good_card v _ hf
  · change (f.map (algebraMap K (LocalField v))).discInvariant≠0
    rw [BinaryQuartic.map_discInvariant]
    exact (map_ne_zero _).mpr hd
  · have he := quarticLocalDiscOrder_eq_coeffOrder f hd v hf
    rw [hv] at he
    exact_mod_cast he

namespace QuarticDescent

theorem local_integral_arrival (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (v : FinitePrime K) (hp : 0≤contentOrder v p) :
    ∃ a : LocalQuarticPGL v,(a • quarticAdelicModel f.val v).IsLocalIntegral v := by
  let φ := algebraMap K (LocalField v)
  obtain ⟨hA,hB⟩ := nonnegative_content_orders p v hp
  have hA' := localValuation_algebraMap_le_one v p.val.1 hA
  have hB' := localValuation_algebraMap_le_one v p.val.2 hB
  obtain ⟨g,hg,h⟩ := (QuarticComparison.soluble_iff φ p f).mp (hs.1 v)
  rcases h with h|⟨x,y,he,h⟩
  · let G := GeneralLinearGroup.mkOfDetNeZero g hg
    refine ⟨op (ProjGenLinGroup.mk G),?_⟩
    rw [quarticProjective_smul_mk]
    change ((f.val.map φ).transform g).IsLocalIntegral v
    rw [h]
    refine ⟨by simp [trivialQuartic],localValuation_nat_le v 4,by simp [trivialQuartic],?_,?_⟩
    · change localValuation v (4*φ p.val.1)≤1
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (localValuation_nat_le v 4)).trans hA'
    · change localValuation v (4*φ p.val.2)≤1
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (localValuation_nat_le v 4)).trans hB'
  · obtain ⟨g',hg',hi⟩ := pointQuartic_has_integral_transform v (φ p.val.1) (φ p.val.2) x y hA' hB' he
    let G := GeneralLinearGroup.mkOfDetNeZero (g*g') (by rw [det_mul]; exact mul_ne_zero hg hg')
    refine ⟨op (ProjGenLinGroup.mk G),?_⟩
    rw [quarticProjective_smul_mk]
    change ((f.val.map φ).transform (g*g')).IsLocalIntegral v
    rwa [←BinaryQuartic.transform_mul,h]

theorem local_admissible_finite_nonempty (p : Pair K) (f : Fiber p) (hs : Soluble f.val)
    (v : FinitePrime K) (hp : 0≤contentOrder v p) :
    Finite (LocalQuarticAdmissible v (quarticAdelicModel f.val v)) ∧
      Nonempty (LocalQuarticAdmissible v (quarticAdelicModel f.val v)) := by
  obtain ⟨a,ha⟩ := local_integral_arrival p f hs v hp
  have hd : (quarticAdelicModel f.val v).discInvariant≠0 := by
    change (f.val.map (algebraMap K (LocalField v))).discInvariant≠0
    rw [BinaryQuartic.map_discInvariant]
    exact (map_ne_zero _).mpr f.property.2.2
  exact ⟨localQuarticAdmissible_finite_of_arrival v _ hd a ha,
    ⟨admissibleCosetMk (localQuarticU v) (quarticAdelicModel f.val v) id (fun x=>x.IsLocalIntegral v) a ha⟩⟩

end QuarticDescent
end SelmerRank
