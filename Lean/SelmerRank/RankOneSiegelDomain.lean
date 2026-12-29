import SelmerRank.QuarticArchHaar
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
open scoped Pointwise Classical ENNReal
namespace SelmerRank
variable {G : Type} [Group G]

def siegelBand (Ω : Set G) (a : G) (C : Subgroup G) : Set G :=
  Ω * {a} * (C : Set G)

theorem mem_siegelBand {Ω : Set G} {a : G} {C : Subgroup G} {x : G} :
    x ∈ siegelBand Ω a C ↔ ∃ g ∈ Ω, ∃ k ∈ C, g * a * k = x := by
  constructor
  · rintro ⟨_,⟨g,hg,_,rfl,rfl⟩,k,hk,rfl⟩
    exact ⟨g,hg,k,hk,rfl⟩
  · rintro ⟨g,hg,k,hk,rfl⟩
    exact ⟨_,⟨g,hg,a,rfl,rfl⟩,k,hk,rfl⟩

/-- In the rank-one case the split torus centralizes the intersection
of the minimal parabolic with the maximal compact. Disjointness of the
left translates can be checked against one compact set, independent of a. -/
theorem siegelBand_disjoint (P C : Subgroup G) (Ω : Set G) (hΩ : Ω ⊆ (P : Set G))
    (a : G) (ha : a ∈ P) (hcomm : ∀ k ∈ P, k ∈ C → Commute a k)
    (u v : G) (hu : u ∈ P) (hv : v ∈ P) (hsep : u⁻¹ * v ∉ Ω * (C : Set G) * Ω⁻¹) :
    Disjoint ((a⁻¹ * u) • siegelBand Ω a C) ((a⁻¹ * v) • siegelBand Ω a C) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨_,h,rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨g,hg,k,hk,rfl⟩ := mem_siegelBand.mp h
  obtain ⟨_,h,he⟩ := Set.mem_smul_set.mp hy
  obtain ⟨g',hg',k',hk',rfl⟩ := mem_siegelBand.mp h
  change a⁻¹*v*(g'*a*k')=a⁻¹*u*(g*a*k) at he
  have he' : v*(g'*a*k')=u*(g*a*k) := by
    rw [mul_assoc,mul_assoc a⁻¹] at he
    exact mul_left_cancel he
  let t := k*k'⁻¹
  have htC : t ∈ C := C.mul_mem hk (C.inv_mem hk')
  have ht : t = a⁻¹*g⁻¹*u⁻¹*v*g'*a := by
    change k*k'⁻¹ = _
    calc
      _ = a⁻¹*g⁻¹*u⁻¹*(u*(g*a*k))*k'⁻¹ := by group
      _ = _ := by rw [←he']; group
  have htP : t ∈ P := by
    rw [ht]
    exact P.mul_mem (P.mul_mem (P.mul_mem (P.mul_mem (P.mul_mem
      (P.inv_mem ha) (P.inv_mem (hΩ hg))) (P.inv_mem hu)) hv) (hΩ hg')) ha
  have heq : g*t*g'⁻¹ = u⁻¹*v := by
    calc
      _ = g*(a*t*a⁻¹)*g'⁻¹ := by rw [(hcomm t htP htC).eq]; group
      _ = _ := by rw [ht]; group
  exact hsep ⟨_,⟨g,hg,t,htC,rfl⟩,g'⁻¹,Set.mem_inv.mpr (by rwa [inv_inv]),heq⟩

theorem siegelBand_subset {C : Subgroup G} {Ω B D : Set G} {a u : G}
    (hΩ : ∀ g ∈ Ω, a⁻¹ * g * a ∈ D) (hu : a⁻¹ * u * a ∈ B) :
    (a⁻¹ * u) • siegelBand Ω a C ⊆ B * D * (C : Set G) := by
  intro x hx
  obtain ⟨_,h,rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨g,hg,k,hk,rfl⟩ := mem_siegelBand.mp h
  refine ⟨_,⟨_,hu,_,hΩ g hg,rfl⟩,k,hk,?_⟩
  change a⁻¹*u*a*(a⁻¹*g*a)*k=a⁻¹*u*(g*a*k)
  group

end SelmerRank

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem siegelBand_measure (P C : Subgroup G) (Ω B D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (a : G) (ha : a ∈ P) (hcomm : ∀ k ∈ P, k ∈ C → Commute a k)
    (hd : ∀ g ∈ Ω, a⁻¹ * g * a ∈ D)
    (j : ℕ) (u : ℕ → G) (hu : ∀ i, u i ∈ P)
    (hsep : ∀ i k, i ≠ k → (u i)⁻¹ * u k ∉ Ω * (C : Set G) * Ω⁻¹)
    (hb : ∀ i < 2^j, a⁻¹ * u i * a ∈ B) :
    μ (siegelBand Ω a C) ≤ μ (B * D * (C : Set G)) * (2:ℝ≥0∞)⁻¹^j := by
  let S := siegelBand Ω a C
  let F := fun i : Fin (2^j) => (a⁻¹ * u i.val) • S
  have hpair : Pairwise (Function.onFun Disjoint F) := fun i k hik =>
    siegelBand_disjoint P C Ω hΩ a ha hcomm (u i.val) (u k.val) (hu _) (hu _)
      (hsep _ _ (fun h => hik (Fin.ext h)))
  have hcS : IsCompact S := (hc.mul isCompact_singleton).mul hC
  have hm (i) : MeasurableSet (F i) := (hcS.smul (a⁻¹ * u i.val)).isClosed.measurableSet
  have hsub : (⋃ i, F i) ⊆ B * D * (C : Set G) :=
    Set.iUnion_subset fun i => siegelBand_subset hd (hb _ i.isLt)
  have he (i) : μ (F i)=μ S := measure_smul μ _ S
  have hle : (2:ℝ≥0∞)^j * μ S ≤ μ (B * D * (C : Set G)) := by
    have hh := measure_mono (μ:=μ) hsub
    rw [measure_iUnion hpair hm,tsum_fintype] at hh
    simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] using hh
  rw [←ENNReal.inv_pow,mul_comm _ ((_ ^ j : ℝ≥0∞)⁻¹),←ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mpr
    (by rw [mul_comm]; exact hle)

theorem siegelBand_tail (P C : Subgroup G) (Ω B D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (a : ℕ → G) (ha : ∀ j, a j ∈ P) (hcomm : ∀ j k, k ∈ P → k ∈ C → Commute (a j) k)
    (hd : ∀ j g, g ∈ Ω → (a j)⁻¹ * g * a j ∈ D)
    (u : ℕ → G) (hu : ∀ i, u i ∈ P)
    (hsep : ∀ i k, i ≠ k → (u i)⁻¹ * u k ∉ Ω * (C : Set G) * Ω⁻¹)
    (hb : ∀ j i, i < 2^j → (a j)⁻¹ * u i * a j ∈ B)
    (J : ℕ) :
    μ (⋃ j : ℕ, siegelBand Ω (a (J+j)) C) ≤
      μ (B * D * (C : Set G)) * (2:ℝ≥0∞)⁻¹^J * 2 := by
  apply (measure_iUnion_le _).trans
  calc
    _ ≤ ∑' j : ℕ, μ (B * D * (C : Set G)) * (2:ℝ≥0∞)⁻¹^(J+j) :=
      ENNReal.tsum_le_tsum fun j => siegelBand_measure μ P C Ω B D hΩ hc hC (a (J+j))
        (ha _) (hcomm _) (hd _) (J+j) u hu hsep (hb _)
    _ = _ := by
      simp_rw [pow_add,←mul_assoc]
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]

end SelmerRank

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- A single real unipotent line already gives a power saving. The
function b can be a norm of an entry of the adjoint representation. -/
theorem siegelBand_decay (P C : Subgroup G) (Ω D : Set G)
    (hΩ : Ω ⊆ (P : Set G)) (hc : IsCompact Ω) (hC : IsCompact (C : Set G)) (hD : IsCompact D)
    (a : ℕ → G) (ha : ∀ j, a j ∈ P) (hcomm : ∀ j k, k ∈ P → k ∈ C → Commute (a j) k)
    (hd : ∀ j g, g ∈ Ω → (a j)⁻¹ * g * a j ∈ D)
    (u : ℝ → G) (hu : ∀ x, u x ∈ P) (hu' : Continuous u)
    (hsub : ∀ x y, (u x)⁻¹ * u y = u (y-x))
    (hcontract : ∀ j (x : ℝ), (a j)⁻¹ * u x * a j = u (x / (2:ℝ)^j))
    (b : G → ℝ) (hb : Continuous b) (huge : ∀ x, |x| ≤ b (u x)) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ J : ℕ, μ (⋃ j : ℕ, siegelBand Ω (a (J+j)) C) ≤ M * (2:ℝ≥0∞)⁻¹^J := by
  obtain ⟨r,hr⟩ := (((hc.mul hC).mul hc.inv).image hb).bddAbove
  let l := max r 0 + 1
  have hl : 0 < l := by dsimp [l]; linarith [le_max_right r (0:ℝ)]
  have hl' : r < l := by dsimp [l]; linarith [le_max_left r (0:ℝ)]
  let U := fun i : ℕ => u (l*i)
  let B := u '' Set.Icc 0 l
  have hB : IsCompact B := isCompact_Icc.image hu'
  have hsep (i k : ℕ) (hik : i ≠ k) : (U i)⁻¹ * U k ∉ Ω * (C : Set G) * Ω⁻¹ := by
    unfold U
    rw [hsub]
    intro h
    have hle := (huge _).trans (hr (Set.mem_image_of_mem _ h))
    have hdiff : (1:ℝ) ≤ |(k:ℝ)-i| := by
      rcases hik.lt_or_gt with hlt|hlt
      · exact (le_sub_iff_add_le'.mpr (by exact_mod_cast Nat.succ_le_of_lt hlt)).trans (le_abs_self _)
      · rw [abs_sub_comm]
        exact (le_sub_iff_add_le'.mpr (by exact_mod_cast Nat.succ_le_of_lt hlt)).trans (le_abs_self _)
    rw [←mul_sub,abs_mul,abs_of_pos hl] at hle
    exact hl'.not_ge ((le_mul_of_one_le_right hl.le hdiff).trans hle)
  have hbounded (j i : ℕ) (hi : i < 2^j) : (a j)⁻¹ * U i * a j ∈ B := by
    rw [show U i = u (l*i) from rfl,hcontract]
    refine Set.mem_image_of_mem _ ⟨by positivity,?_⟩
    exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) hl.le)
  refine ⟨μ (B * D * (C : Set G)) * 2,
    ENNReal.mul_ne_top ((hB.mul hD).mul hC).measure_lt_top.ne (by finiteness),fun J => ?_⟩
  exact (siegelBand_tail μ P C Ω B D hΩ hc hC a ha hcomm hd U
    (fun _ => hu _) hsep hbounded J).trans_eq (by ac_rfl)

end SelmerRank

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

omit [T2Space G] in
theorem discreteSubgroup_fundamentalDomain_subset
    (Γ : Subgroup G) [Countable Γ] [DiscreteTopology Γ] [SecondCountableTopology G]
    (S : Set G) (hS : MeasurableSet S) (hcov : ∀ x : G, ∃ γ : Γ, (γ : G) * x ∈ S) :
    ∃ F ⊆ S, MeasurableSet F ∧ IsFundamentalDomain Γ F μ := by
  obtain ⟨U,hU,hfull,hsep⟩ := discreteSubgroup_countable_windows Γ
  let V := fun n => U n ∩ S
  have hm (n : ℕ) : MeasurableSet (V n) := (hU n).measurableSet.inter hS
  have hsat (n : ℕ) : MeasurableSet (subgroupSaturation Γ V n) := by
    have he : subgroupSaturation Γ V n = ⋃ γ : Γ, (fun x => (γ : G)*x) ⁻¹' V n := by
      ext x
      rw [Set.mem_iUnion]
      rfl
    rw [he]
    exact MeasurableSet.iUnion fun _ => (hm n).preimage (continuous_const.mul continuous_id).measurable
  have hf : MeasurableSet (subgroupFundamentalSet Γ V) :=
    MeasurableSet.iUnion fun n => (hm n).diff (MeasurableSet.iUnion fun m => hsat m.val)
  have hs : subgroupFundamentalSet Γ V ⊆ S := Set.iUnion_subset fun _ _ hx => hx.1.2
  refine ⟨subgroupFundamentalSet Γ V,hs,hf,IsFundamentalDomain.mk' hf.nullMeasurableSet ?_⟩
  intro x
  have hex : ∃ n, x ∈ subgroupSaturation Γ V n := by
    obtain ⟨γ,hγ⟩ := hcov x
    have h : (γ:G)*x ∈ ⋃ n, U n := by rw [hfull]; exact Set.mem_univ _
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact ⟨n,γ,hn,hγ⟩
  let n := Nat.find hex
  obtain ⟨γ,hγ⟩ := Nat.find_spec hex
  have hγ' : (γ:G)*x ∈ subgroupFirstWindow Γ V n := by
    refine ⟨hγ,?_⟩
    intro h
    obtain ⟨m,hm'⟩ := Set.mem_iUnion.mp h
    have hm'' := (subgroupSaturation_mul_iff Γ V m.val γ x).mp hm'
    exact (not_lt_of_ge (Nat.find_min' hex hm'')) m.property
  refine ⟨γ,Set.mem_iUnion.mpr ⟨n,hγ'⟩,?_⟩
  intro δ hδ
  obtain ⟨m,hm'⟩ := Set.mem_iUnion.mp hδ
  exact subgroupFirstWindow_unique Γ V (fun j a b ha hb => hsep j a b ha.1 hb.1)
    x δ γ m n hm' hγ'

variable [μ.IsHaarMeasure]

def siegelBandUnion {ι : Type} (δ : ι → G) (Ω : Set G) (a : ℕ → G) (C : Subgroup G) (J : ℕ) :
    Set G := ⋃ i : ι, (δ i) • (⋃ j : ℕ, siegelBand Ω (a (J+j)) C)

theorem siegelBandUnion_measurable {ι : Type} [Countable ι] (δ : ι → G)
    (Ω : Set G) (a : ℕ → G) (C : Subgroup G) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (J : ℕ) : MeasurableSet (siegelBandUnion δ Ω a C J) := by
  apply MeasurableSet.iUnion
  intro i
  rw [Set.smul_set_iUnion]
  exact MeasurableSet.iUnion fun _ => (IsCompact.smul (δ i)
    ((hc.mul isCompact_singleton).mul hC)).isClosed.measurableSet

omit [T2Space G] in
theorem siegelBandUnion_measure {ι : Type} [Fintype ι] (δ : ι → G)
    (Ω : Set G) (a : ℕ → G) (C : Subgroup G) (J : ℕ) :
    μ (siegelBandUnion δ Ω a C J) ≤ (Fintype.card ι:ℝ≥0∞) *
      μ (⋃ j : ℕ, siegelBand Ω (a (J+j)) C) := by
  apply (measure_iUnion_le _).trans_eq
  rw [tsum_fintype]
  simp [measure_smul]

end SelmerRank

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

def siegelBody {ι : Type} (δ : ι → G) (Ω : Set G) (a : ℕ → G) (C : Subgroup G) (T : ℝ) :
    Set G := ⋃ i : ι, ⋃ j : {j : ℕ // (2:ℝ)^j ≤ T}, δ i • siegelBand Ω (a j.val) C

theorem siegelBody_measurable {ι : Type} [Countable ι] (δ : ι → G)
    (Ω : Set G) (a : ℕ → G) (C : Subgroup G) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (T : ℝ) : MeasurableSet (siegelBody δ Ω a C T) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (IsCompact.smul (δ i)
    ((hc.mul isCompact_singleton).mul hC)).isClosed.measurableSet

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem siegelBody_compl_subset {ι : Type} (δ : ι → G)
    (Ω : Set G) (a : ℕ → G) (C : Subgroup G) {F : Set G}
    (hF : F ⊆ siegelBandUnion δ Ω a C 0) {T : ℝ} {J : ℕ} (hJ : (2:ℝ)^J ≤ T) :
    F \ siegelBody δ Ω a C T ⊆ siegelBandUnion δ Ω a C (J+1) := by
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hF hx)
  obtain ⟨z,hz,rfl⟩ := Set.mem_smul_set.mp hi
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
  rw [zero_add] at hj
  have hgt : J < j := by
    by_contra! hle
    have hle' := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hle).trans hJ
    exact hx' (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨⟨j,hle'⟩,Set.mem_smul_set.mpr ⟨z,hj,rfl⟩⟩⟩)
  refine Set.mem_iUnion.mpr ⟨i,Set.mem_smul_set.mpr ⟨z,Set.mem_iUnion.mpr ⟨j-(J+1),?_⟩,rfl⟩⟩
  rwa [Nat.add_sub_of_le hgt]

/-- Reduction provides a covering by finitely many rational translates.
The Borel domain inside it and the estimate after truncation require
only Haar invariance and the decay of the dyadic bands. -/
theorem siegelBody_reduced_domain
    (Γ : Subgroup G) [Countable Γ] [DiscreteTopology Γ] [SecondCountableTopology G]
    {ι : Type} [Fintype ι] (δ : ι → G)
    (Ω : Set G) (a : ℕ → G) (C : Subgroup G) (hc : IsCompact Ω) (hC : IsCompact (C : Set G))
    (hcov : ∀ x : G, ∃ γ : Γ, (γ : G) * x ∈ siegelBandUnion δ Ω a C 0)
    (hdecay : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ J : ℕ,
      μ (⋃ j : ℕ, siegelBand Ω (a (J+j)) C) ≤ M * (2:ℝ≥0∞)⁻¹^J) :
    ∃ F ⊆ siegelBandUnion δ Ω a C 0, MeasurableSet F ∧ IsFundamentalDomain Γ F μ ∧
      μ F ≠ ⊤ ∧ ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ T : ℝ, 1 ≤ T →
      μ (F \ siegelBody δ Ω a C T) ≤ M * (ENNReal.ofReal T)⁻¹ := by
  obtain ⟨F,hF,hm,hfd⟩ := discreteSubgroup_fundamentalDomain_subset μ Γ _
    (siegelBandUnion_measurable δ Ω a C hc hC 0) hcov
  obtain ⟨M,hM,hd⟩ := hdecay
  let B := (Fintype.card ι:ℝ≥0∞)*M
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hM
  have htail (J : ℕ) : μ (siegelBandUnion δ Ω a C J) ≤ B * (2:ℝ≥0∞)⁻¹^J := by
    apply (siegelBandUnion_measure μ δ Ω a C J).trans
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_right (hd J) _
  refine ⟨F,hF,hm,hfd,?_,B,hB,?_⟩
  · have he := (measure_mono hF).trans (htail 0)
    rw [pow_zero,mul_one] at he
    exact ne_top_of_le_ne_top hB he
  · intro T ht
    obtain ⟨J,hJ,hj⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ)<2)
    apply (measure_mono (siegelBody_compl_subset δ Ω a C hF hJ)).trans
    apply (htail (J+1)).trans
    rw [←ENNReal.inv_pow]
    apply mul_le_mul_right
    apply ENNReal.inv_le_inv.mpr
    simpa using ENNReal.ofReal_le_ofReal hj.le

end SelmerRank

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]


/-- Dyadic specialization of the split torus in a rank-one Siegel set.
Only the finite translate covering is used from reduction theory. -/
theorem siegelBandUnion_of_cover
    (Γ P C : Subgroup G) {ι : Type} (δ : ι → G)
    (Ω : Set G) (hc : IsCompact Ω) (hΩ : Ω ⊆ (P : Set G))
    (A : ℝ → G) (hA : ContinuousOn A (Set.Ioi 0)) (ha : ∀ t > 0, A t ∈ P)
    (hmul : ∀ s t, 0 < s → 0 < t → A (s*t)= A s * A t)
    (t : ℝ) (ht : 0 < t)
    (hcov : ∀ x : G, ∃ (γ : Γ) (i : ι) (w : G), w ∈ Ω ∧ ∃ r ≥ t, ∃ k ∈ C,
      (γ : G) * x = δ i * (w * A r * k)) :
    ∃ Ω' : Set G, IsCompact Ω' ∧ Ω' ⊆ (P : Set G) ∧
      ∀ x : G, ∃ γ : Γ, (γ : G) * x ∈ siegelBandUnion δ Ω' (fun j => A (2^j)) C 0 := by
  let H := Set.Icc t (2*t)
  have hpos : H ⊆ Set.Ioi 0 := fun _ hr => ht.trans_le hr.1
  have hcompact : IsCompact (A '' H) := isCompact_Icc.image_of_continuousOn (hA.mono hpos)
  refine ⟨Ω * A '' H,hc.mul hcompact,?_,?_⟩
  · rintro _ ⟨g,hg,_,⟨r,hr,rfl⟩,rfl⟩
    exact P.mul_mem (hΩ hg) (ha r (hpos hr))
  · intro x
    obtain ⟨γ,i,w,hw,r,hr,k,hk,he⟩ := hcov x
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div ht).mpr hr) (by norm_num : (1:ℝ)<2)
    have hpow : 0 < (2:ℝ)^j := by positivity
    have hband : r / (2:ℝ)^j ∈ H := by
      constructor
      · rw [le_div_iff₀ hpow,mul_comm]
        exact (le_div_iff₀ ht).mp hj
      · apply (div_le_iff₀ hpow).mpr
        have hh := (div_lt_iff₀ ht).mp hj'
        rw [pow_succ] at hh
        nlinarith
    refine ⟨γ,Set.mem_iUnion.mpr ⟨i,Set.mem_smul_set.mpr
      ⟨w * A r * k,Set.mem_iUnion.mpr ⟨j,?_⟩,he.symm⟩⟩⟩
    apply mem_siegelBand.mpr
    refine ⟨w * A (r/2^j),⟨w,hw,_,Set.mem_image_of_mem _ hband,rfl⟩,k,hk,?_⟩
    rw [zero_add,mul_assoc w,←hmul _ _ (hpos hband) hpow,div_mul_cancel₀ _ hpow.ne']

end SelmerRank

namespace SelmerRank
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- A rank-one reduction theorem for the truncation used in the quartic
average. The torus coordinate is the ordinary real dilation at every place.
The only covering hypothesis is the explicit Siegel-set cover. -/
theorem rankOneSiegel_reduced_domain
    (Γ P C : Subgroup G) [Countable Γ] [DiscreteTopology Γ] [SecondCountableTopology G]
    {ι : Type} [Fintype ι] (δ : ι → G)
    (Ω : Set G) (hc : IsCompact Ω) (hΩ : Ω ⊆ (P : Set G)) (hC : IsCompact (C : Set G))
    (A : ℝ → G) (hA : ContinuousOn A (Set.Ioi 0)) (ha : ∀ t > 0, A t ∈ P)
    (hmul : ∀ s t, 0 < s → 0 < t → A (s*t)= A s * A t)
    (hcomm : ∀ t > 0, ∀ k ∈ P, k ∈ C → Commute (A t) k)
    (d : G × ℝ → G) (hd : ContinuousOn d ((P : Set G) ×ˢ Set.Icc 0 1))
    (hdiag : ∀ g ∈ P, ∀ t ≥ (1:ℝ), d (g,t⁻¹) = (A t)⁻¹ * g * A t)
    (u : ℝ → G) (hu : ∀ x, u x ∈ P) (hu' : Continuous u)
    (hsub : ∀ x y, (u x)⁻¹ * u y = u (y-x))
    (hcontract : ∀ t ≥ (1:ℝ), ∀ x, (A t)⁻¹ * u x * A t = u (x/t))
    (b : G → ℝ) (hb : Continuous b) (huge : ∀ x, |x| ≤ b (u x))
    (t : ℝ) (ht : 0 < t)
    (hcov : ∀ x : G, ∃ (γ : Γ) (i : ι) (w : G), w ∈ Ω ∧ ∃ r ≥ t, ∃ k ∈ C,
      (γ : G) * x = δ i * (w * A r * k)) :
    ∃ Ω' : Set G, IsCompact Ω' ∧ Ω' ⊆ (P : Set G) ∧
      ∃ F ⊆ siegelBandUnion δ Ω' (fun j => A (2^j)) C 0,
        MeasurableSet F ∧ IsFundamentalDomain Γ F μ ∧ μ F ≠ ⊤ ∧
        ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ T : ℝ, 1 ≤ T →
          μ (F \ siegelBody δ Ω' (fun j => A (2^j)) C T) ≤ M * (ENNReal.ofReal T)⁻¹ := by
  obtain ⟨Ω',hc',hΩ',hcov'⟩ := siegelBandUnion_of_cover Γ P C δ Ω hc hΩ A hA ha hmul t ht hcov
  let D := d '' (Ω' ×ˢ Set.Icc 0 1)
  have hD : IsCompact D := (hc'.prod isCompact_Icc).image_of_continuousOn
    (hd.mono (fun _ h => ⟨hΩ' h.1,h.2⟩))
  have hpos (j : ℕ) : 0 < (2:ℝ)^j := by positivity
  have hone (j : ℕ) : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hd' (j : ℕ) (g : G) (hg : g ∈ Ω') :
      (A (2^j))⁻¹ * g * A (2^j) ∈ D := by
    refine ⟨(g,((2:ℝ)^j)⁻¹),⟨hg,inv_nonneg.mpr (hpos j).le,inv_le_one_of_one_le₀ (hone j)⟩,?_⟩
    exact hdiag g (hΩ' hg) _ (hone j)
  refine ⟨Ω',hc',hΩ',siegelBody_reduced_domain μ Γ δ Ω' _ C hc' hC hcov' ?_⟩
  exact siegelBand_decay μ P C Ω' D hΩ' hc' hC hD (fun j => A (2^j))
    (fun j => ha _ (hpos j)) (fun j => hcomm _ (hpos j)) hd'
    u hu hu' hsub (fun j => hcontract _ (hone j)) b hb huge

end SelmerRank
