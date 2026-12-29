import SelmerRank.HigherHilbertRamOrder
import SelmerRank.HigherHilbertNontrivial
import SelmerRank.HigherHilbertLocalPair
import SelmerRank.HigherHilbertArchSign

/-! The nonsplit unramified norm test at every residue characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Filter InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    [NumberField (QuadraticField d h)] (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "τ" => transportedFinitePrime σ.toRingEquiv
local notation "r" => quadraticRoot d h
local notation "i" => algebraMap K L

open CubicDivisor CubicIdealSeries
local notation "R" => ramified K L


include hσ in
theorem inert_norm_order (w : FinitePrime L) (hw : τ w = w)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) (x : Lˣ) :
    ordPrime K (underPrime K w) (quadraticNormValue d h σ hσ x) = 2 * ordPrime L w x := by
  have hz := base_order (K:=K) w (quadraticNormValue d h σ hσ x)
  rw [quadratic_norm_value,he,Nat.cast_one,one_mul] at hz
  change ordPrime L w (x * Units.map σ.toRingEquiv.toMonoidHom x) = _ at hz
  rw [ordPrime_mul,quadratic_order_transport,hw] at hz
  omega

omit [NumberField (QuadraticField d h)] in
include hσ in
theorem inert_norm_approx (v : FinitePrime K) (z : (LocalField v)ˣ)
    (hz : z ∈ quadraticNorms (finiteUnitsMap v d)) :
    ∃ x : Lˣ, (localOrder v z).toAdd = ordPrime K v (quadraticNormValue d h σ hσ x) := by
  obtain ⟨a,b,hz⟩ := hz
  let j := algebraMap K (LocalField v)
  let g := fun p : LocalField v × LocalField v => p.1^2 - j d.val * p.2^2
  have hg : Continuous g := by unfold g; fun_prop
  have hh : IsOpen {p | localValuation v (g p / z.val - 1) ≤ residueThreshold 1} :=
    (localValuation_ball_open v 1 1).preimage (hg.div_const z.val)
  have hp : (a,b) ∈ {p | localValuation v (g p / z.val - 1) ≤ residueThreshold 1} := by
    change localValuation v ((a^2 - (finiteUnitsMap v d).val*b^2)/z.val - 1) ≤ _
    rw [hz,div_self z.ne_zero,sub_self,map_zero]
    exact zero_le
  have hd := (v.denseRange_algebraMap K).prodMap (v.denseRange_algebraMap K)
  obtain ⟨⟨c,e⟩,hc⟩ := hd.exists_mem_open hh ⟨_,hp⟩
  let t := c^2 - d.val * e^2
  have ht : localValuation v (j t / z.val - 1) ≤ residueThreshold 1 := by
    unfold t
    rw [map_sub j,map_pow,map_mul,map_pow]
    exact hc
  have hu := hilbert_one_near v 1 (by decide) _ ht
  have ht₀ : t ≠ 0 := by
    intro he'
    rw [he',map_zero,zero_div,map_zero] at hu
    exact zero_ne_one hu
  let y := Units.mk0 t ht₀
  have hn : y ∈ quadraticNorms d := ⟨c,e,rfl⟩
  rw [←quadratic_norm_value_range d h σ hσ] at hn
  obtain ⟨x,hx⟩ := hn
  refine ⟨x,?_⟩
  rw [hx,←local_order_global]
  have h₁ : localOrder v (finiteUnitsMap v y / z) = 1 := by
    apply Multiplicative.toAdd.injective
    change -(localValuation v _).log = 0
    rw [Units.val_div_eq_div_val]
    change -(localValuation v (j t / z.val)).log = 0
    rw [hu,WithZero.log_one,neg_zero]
  rw [map_div,div_eq_one] at h₁
  exact congrArg Multiplicative.toAdd h₁.symm


include hσ in
theorem inert_norm_iff (w : FinitePrime L) (hw : τ w = w)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) (z : (LocalField (underPrime K w))ˣ) :
    z ∈ quadraticNorms (finiteUnitsMap (underPrime K w) d) ↔
      (2:ℤ) ∣ (localOrder (underPrime K w) z).toAdd := by
  let v := underPrime K w
  let H := quadraticNorms (finiteUnitsMap v d)
  have hn : ∀ y ∈ H, (2:ℤ) ∣ (localOrder v y).toAdd := by
    intro y hy
    obtain ⟨x,hx⟩ := inert_norm_approx d h σ hσ v y hy
    rw [hx,inert_norm_order d h σ hσ w hw he]
    exact dvd_mul_right _ _
  refine ⟨hn z,fun hz => ?_⟩
  have h₂ : H.index = 2 := hilbert_nonsplit_index v _ fun y hy =>
    (quadratic_split_prime d h σ hσ w ⟨y,hy⟩) hw
  let π := finiteUnitsMap v (globalUniformizer v)
  have hπ : (localOrder v π).toAdd = 1 :=
    (local_order_global v _).trans (globalUniformizer_order v)
  have hp : π ∉ H := fun h' => by
    have he' := hn π h'
    rw [hπ] at he'
    norm_num at he'
  by_contra h'
  have h₁ : z*π ∈ H := (Subgroup.mul_mem_iff_of_index_two h₂).mpr (iff_of_false h' hp)
  have h₃ := hn _ h₁
  rw [map_mul] at h₃
  change 2 ∣ (localOrder v z).toAdd + (localOrder v π).toAdd at h₃
  rw [hπ] at h₃
  change 2 ∣ (localOrder v z).toAdd at hz
  omega


include hσ in
theorem unramified_bit (v : FinitePrime K) (he : ∀ w : FinitePrime L, underPrime K w = v →
    w.asIdeal.ramificationIdx (𝓞 K) = 1) (a : Kˣ) :
    finiteHilbertBit v d a = if (primesAbove (K:=L) v).card = 2 then 0 else (ordPrime K v a : ZMod 2) := by
  obtain ⟨w,rfl⟩ : ∃ w : FinitePrime L, underPrime K w = v := over_exists v
  simp only [quadratic_prime_card d h σ hσ]
  by_cases ht : τ w = w
  · rw [ite_eq_right (not_not.mpr ht)]
    have h₀ : finiteHilbertBit (underPrime K w) d a = 0 ↔ (ordPrime K (underPrime K w) a : ZMod 2) = 0 := by
      rw [finiteHilbertBit,normBit_eq_zero,inert_norm_iff d h σ hσ w ht (he w rfl),
        local_order_global,ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
    generalize finiteHilbertBit (underPrime K w) d a = x at h₀ ⊢
    generalize (ordPrime K (underPrime K w) a : ZMod 2) = y at h₀ ⊢
    exact (show ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y by decide) x y h₀
  · rw [ite_eq_left ht,finiteHilbertBit,normBit_eq_zero]
    obtain ⟨y,hy⟩ := quadratic_prime_split d h σ hσ w ht
    have h₁ : y ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by decide)] at hy
      exact (map_ne_zero_iff _ (algebraMap K (LocalField (underPrime K w))).injective).mpr d.ne_zero hy.symm
    have h₂ := (finiteUnitsMap (underPrime K w) a).ne_zero
    refine ⟨((finiteUnitsMap (underPrime K w) a).val+1)/2,
      (1-(finiteUnitsMap (underPrime K w) a).val)/(2*y),?_⟩
    change _ - algebraMap K _ d.val * _ = _
    rw [←hy]
    field_simp
    ring

end SelmerRank.HigherRecord

