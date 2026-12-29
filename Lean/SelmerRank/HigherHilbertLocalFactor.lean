import SelmerRank.HigherHilbertTraceOrder

/-! Norm and difference on the trace quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField Subgroup
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
    (d : (LocalField v)ˣ) (h : ∀ x : LocalField v, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[LocalField v] QuadraticField d h) (hσ : σ ≠ 1)
    (hd : localValuation v d.val ≤ 1) (n : ℕ) (hn : localNatOrder v (2:LocalIntegers v) < n)
local notation "F" => LocalField v
local notation "E" => QuadraticField d h
local notation "i" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "U" => hilbertTrace v d h hd n hn
local notation "N" => quadraticNormValue d h σ hσ
local notation "w" => localValuation v
local notation "e" => localNatOrder v (2:LocalIntegers v)
local notation "π" => (j) (finiteUnitsMap v (globalUniformizer v))

local notation "B" => Eˣ ⧸ U
local notation "q" => QuotientGroup.mk' U

theorem trace_map {V : Eˣ →* Eˣ} (hV : (U).map V ≤ U) :
    U ≤ ((q).comp V).ker :=
  fun x hx => (QuotientGroup.eq_one_iff _).mpr (hV ⟨x,hx,rfl⟩)

include hσ in
def traceNorm : B →* B :=
  QuotientGroup.lift U ((q).comp (hilbertNorm d h σ))
    (trace_map v d h hd n hn ((hilbert_trace_norm v d h σ hσ hd n hn).le.trans inf_le_left))

include hσ in
def traceDiff (hm : 2*e ≤ n) : B →* B :=
  QuotientGroup.lift U ((q).comp (hilbertDiff d h σ))
    (trace_map v d h hd n hn ((hilbert_trace_difference v d h σ hσ hd n hn hm).le.trans inf_le_left))

include hσ in
theorem trace_quotient_exact (hm : 2*e ≤ n) :
    (traceNorm v d h σ hσ hd n hn).ker = (traceDiff v d h σ hσ hd n hn hm).range := by
  ext x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U x
  constructor
  · intro hx
    have hp : hilbertNorm d h σ y ∈ U := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨z,hz⟩ := hilbert_trace_exact v d h σ hσ hd n hn y hp
    exact ⟨q z,QuotientGroup.eq_iff_div_mem.mpr hz⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective U x
    rw [←hx]
    change q (hilbertNorm d h σ (hilbertDiff d h σ z)) = 1
    rw [show hilbertNorm d h σ (hilbertDiff d h σ z) = 1 from
      (hilbert_norm_kernel d h σ hσ).le ⟨z,rfl⟩,map_one]

include hσ in
theorem trace_quotient_fixed (hm : 2*e ≤ n) :
    (traceDiff v d h σ hσ hd n hn hm).ker = ((q).comp j).range := by
  ext x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U x
  constructor
  · intro hx
    have hp : hilbertDiff d h σ y ∈ U := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨z,hz⟩ := hilbert_trace_base v d h σ hσ hd n hn hm y hp
    exact ⟨z,(QuotientGroup.eq_iff_div_mem.mpr hz).symm⟩
  · rintro ⟨z,hz⟩
    rw [←hz]
    change q (hilbertDiff d h σ (j z)) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [show hilbertDiff d h σ (j z) = 1 from by
      apply Units.ext
      rw [hilbert_diff_value]
      change σ (i z.val)/i z.val = 1
      rw [σ.commutes,div_self ((map_ne_zero_iff _ (i).injective).mpr z.ne_zero)]]
    exact (U).one_mem

include hσ in
theorem trace_quotient_norm (hm : 2*e ≤ n) :
    (traceNorm v d h σ hσ hd n hn).range ≤ (traceDiff v d h σ hσ hd n hn hm).ker := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective U x
  change q (hilbertDiff d h σ (hilbertNorm d h σ z)) = 1
  rw [show hilbertDiff d h σ (hilbertNorm d h σ z) = 1 from
    hilbert_norm_fixed d h σ hσ ⟨z,rfl⟩,map_one]

include hσ in
theorem trace_quotient_norm_iff (x : Fˣ) :
    q (j x) ∈ (traceNorm v d h σ hσ hd n hn).range ↔ x ∈ quadraticNorms d := by
  rw [←quadratic_norm_local d h σ hσ x]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective U y
    have hp : hilbertNorm d h σ z / j x ∈ U := QuotientGroup.eq_iff_div_mem.mp hy
    have hv : hilbertNorm d h σ z / j x ∈ (hilbertDiff d h σ).ker := by
      apply div_mem (hilbert_norm_fixed d h σ hσ ⟨z,rfl⟩)
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      rw [hilbert_diff_value]
      change σ (i x.val)/i x.val = 1
      rw [σ.commutes,div_self ((map_ne_zero_iff _ (i).injective).mpr x.ne_zero)]
    have ht : hilbertNorm d h σ z / j x ∈ (U).map (hilbertNorm d h σ) := by
      rw [hilbert_trace_norm v d h σ hσ hd n hn]
      exact ⟨hp,hv⟩
    obtain ⟨b,_,hb⟩ := ht
    exact ⟨z/b,by rw [map_div,hb,div_div_eq_mul_div,mul_div_cancel_left]⟩
  · rintro ⟨y,hy⟩
    exact ⟨q y,congrArg q hy⟩

end SelmerRank.HigherRecord

