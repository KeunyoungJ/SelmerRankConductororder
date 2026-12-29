import SelmerRank.HigherRecordMajorant
import SelmerRank.DiscriminantSmallIdealSieve
import SelmerRank.QuarticArchResidueDiscrepancy
import SelmerRank.RecordModulusPrecision

/-! Index the signed expansion by the selected ideal and bound the
number of cylinders for any dimension on the twisted lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant QuarticPoint
variable {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (D : HomogeneousDiscriminant n e) (S : Finset (FinitePrime K))

def selected (I : NonzeroIntegralIdeal K) (x : AdelicVectors K (n+1)) :=
  idealPrimeSupport I \ S ⊆ D.activePrimes S x ∧ D.selectedIdeal S x (idealPrimeSupport I \ S) = I

theorem indices (Y : ℝ) (x : AdelicVectors K (n+1))
    (hnz : ∀ v, D.eval (x v) ≠ 0)
    (hfin : {v : FinitePrime K | x v ∈ D.deepRegion v 2}.Finite)
    (f : AdelicVectors K (n+1) → Finset (FinitePrime K) → ℝ) :
    D.truncatedWeight S Y f x = ∑ I ∈ (finite_nonzeroIdeal_norm_le (K:=K) Y).toFinset,
      if selected D S I x then recordDifference (f x) (idealPrimeSupport I \ S) else 0 := by
  rw [truncatedWeight,←Finset.sum_filter]
  refine Finset.sum_bij' (fun T _ => D.selectedIdeal S x T) (fun I _ => idealPrimeSupport I \ S)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT,hY⟩ := Finset.mem_filter.mp hT
    have h := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hY,?_⟩
    unfold selected
    rw [D.selectedSupport_diff S x hnz hfin T h]
    exact ⟨h,rfl⟩
  · intro I hI
    obtain ⟨hY,hs⟩ := Finset.mem_filter.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1,?_⟩
    rw [hs.2]
    exact (Set.Finite.mem_toFinset _).mp hY
  · exact fun T hT => D.selectedSupport_diff S x hnz hfin T
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
  · exact fun I hI => (Finset.mem_filter.mp hI).2.2
  · intro T hT
    rw [D.selectedSupport_diff S x hnz hfin T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]

abbrev places (I : NonzeroIntegralIdeal K) := S ∪ idealPrimeSupport I
def orders (I : NonzeroIntegralIdeal K) (c : ℕ) (v : places S I) :=
  recordPrecisionOrder S I c v.val

abbrev Residues (I : NonzeroIntegralIdeal K) (c d : ℕ) :=
  TwistedResidueTuple (places S I) (orders S I c) d

abbrev Cylinders (I : NonzeroIntegralIdeal K) (c d : ℕ) :=
  RecordSubset I × Residues S I c d

theorem finite (I : NonzeroIntegralIdeal K) (c d : ℕ) : Finite (Cylinders S I c d) := by
  let : Finite (RecordSubset I) := Finite.of_equiv _ (recordSubsetEquiv I).symm
  let _ := twistedResidueTuple_finite (places S I) (orders S I c) d
  unfold Cylinders
  infer_instance

theorem card (I : NonzeroIntegralIdeal K) (c d : ℕ) :
    Nat.card (Cylinders S I c d) = Nat.card (RecordResidues I (fun _ => recordModulus S I c) d) := by
  let T := places S I
  let n := orders S I c
  let J := recordModulus S I c
  have hfin : ∀ v ∉ T, recordPrecisionOrder S I c v = 0 := by
    intro v hv
    exact ite_eq_right hv
  have hn : (J.val.absNorm:ℝ) = ∏ v : T, primeNorm v.val^(n v) := by
    change ((idealOfOrders (recordPrecisionOrder S I c)).absNorm:ℝ) = _
    rw [idealOfOrders_eq_prod _ T hfin]
    have he := Finset.prod_attach T (fun v => primeNorm v^(recordPrecisionOrder S I c v))
    refine Eq.trans ?_ he.symm
    simp [map_prod,map_pow,primeNorm]
  have ht : Nat.card (TwistedResidueTuple T n d) = J.val.absNorm^d := by
    apply Nat.cast_injective (R:=ℝ)
    rw [twistedResidueTuple_card_real,Nat.cast_pow,hn,←Finset.prod_pow]
    simp_rw [pow_mul]
  change Nat.card (RecordSubset I × TwistedResidueTuple T n d) =
    Nat.card (Σ _ : RecordSubset I, Fin d → (𝓞 K ⧸ J.val))
  rw [Nat.card_congr (Equiv.sigmaEquivProd _ _),Nat.card_prod,Nat.card_prod,ht,
    Nat.card_fun,show Nat.card (Fin d) = d by simp,←Submodule.cardQuot_apply,←Ideal.absNorm_apply]

theorem saving (c d : ℕ) (δ κ : ℝ)
    (hd : 0 < δ) (hk : 0 < κ) (hsmall : δ*(2*c*d+3:ℕ) < κ/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z B : ℝ), 1 ≤ Z → 0 ≤ B →
      ∀ T : Finset (NonzeroIntegralIdeal K), (∀ I ∈ T, (I.val.absNorm:ℝ) ≤ Z^δ) →
      ∀ err : ∀ I, Cylinders S I c d → ℝ,
      (∀ I ∈ T, ∀ z, |err I z| ≤ B*Z^(5/6-κ)) →
      |∑ I ∈ T, ∑ᶠ z, err I z| ≤ C*B*Z^(5/6-κ/2) := by
  obtain ⟨C,hc,h⟩ := recordLatticeError_saving (K:=K) d (2*c) (recordModulusConstant S c)
    (5/6) κ δ hd hk hsmall
  refine ⟨C,hc,?_⟩
  intro Z B hZ hB T hT err he
  apply h Z B hZ hB (fun I _ => recordModulus S I c) (fun I _ => recordModulus_norm_le S I c)
    T hT (fun I => ∑ᶠ z, err I z)
  intro I hI
  let _ := finite S I c d
  let : Fintype (Cylinders S I c d) := Fintype.ofFinite _
  rw [←card,finsum_eq_sum_of_fintype]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun z _ => he I hI z)).trans_eq
    (by simp [Nat.card_eq_fintype_card,mul_assoc]))

end SelmerRank.HigherRecord
