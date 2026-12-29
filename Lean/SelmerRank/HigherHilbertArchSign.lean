import SelmerRank.HigherHilbertBilinear
import SelmerRank.HigherHilbertExtension

/-! Ramified real places of a quadratic extension and the sign of a norm. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open NumberField InfinitePlace
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (d : Kˣ) (h : ∀ x : K, x^2 ≠ d.val)
    (σ : QuadraticField d h ≃ₐ[K] QuadraticField d h) (hσ : σ ≠ 1)
local notation "L" => QuadraticField d h
local notation "ι" => Units.map (RingHom.toMonoidHom (algebraMap K L))

include hσ in
theorem quadratic_arch_ramified (v : InfinitePlace K) :
    ¬ v.IsUnramifiedIn L ↔ ∃ hr : v.IsReal, v.embedding_of_isReal hr d.val < 0 := by
  constructor
  · intro hv
    unfold IsUnramifiedIn at hv
    push Not at hv
    obtain ⟨w,rfl,hw⟩ := hv
    obtain ⟨hc,hr⟩ := not_isUnramified_iff.mp hw
    refine ⟨hr,?_⟩
    by_contra! hd
    let a := Real.sqrt ((w.comap (algebraMap K L)).embedding_of_isReal hr d.val)
    have he : w.embedding (quadraticRoot d h)^2 = (a : ℂ)^2 := by
      rw [← map_pow,quadraticRoot_sq,← Complex.ofReal_pow,show a^2 = _ from Real.sq_sqrt hd,
        embedding_of_isReal_apply,comap_embedding_of_isReal _ hr]
      rfl
    have hreal : star (w.embedding (quadraticRoot d h)) = w.embedding (quadraticRoot d h) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e|e <;> rw [e] <;> simp
    apply (isComplex_iff.mp hc)
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro x
    obtain ⟨b,c,rfl,_⟩ := hilbert_coordinates d h σ hσ x
    have hr' (y : K) : star (w.embedding (algebraMap K L y)) = w.embedding (algebraMap K L y) := by
      change star ((w.embedding.comp (algebraMap K L)) y) = (w.embedding.comp (algebraMap K L)) y
      rw [←comap_embedding_of_isReal _ hr,←embedding_of_isReal_apply hr]
      exact Complex.conj_ofReal _
    change star (w.embedding _) = w.embedding _
    rw [map_add,map_mul,star_add,star_mul,hreal,hr',hr',mul_comm]
  · rintro ⟨hr,hd⟩ hv
    obtain ⟨w,rfl⟩ := comap_surjective (K:=L) v
    obtain hw | hw := isUnramified_iff.mp (hv w rfl)
    · have he : w.embedding_of_isReal hw (quadraticRoot d h)^2 =
        (w.comap (algebraMap K L)).embedding_of_isReal hr d.val := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_pow,embedding_of_isReal_apply,←map_pow,quadraticRoot_sq,
          embedding_of_isReal_apply,comap_embedding_of_isReal _ hr]
        rfl
      exact hd.not_ge (he ▸ sq_nonneg _)
    · exact (not_isReal_iff_isComplex.mpr hw) hr

abbrev quadraticSigns := ({v : InfinitePlace K | v.IsUnramifiedIn L} : Finset _)ᶜ

def quadraticSign : Kˣ →* ((quadraticSigns d h) → Multiplicative (ZMod 2)) where
  toFun a v := Multiplicative.ofAdd (archHilbertBit v.val d a)
  map_one' := by
    funext v
    apply Multiplicative.toAdd.injective
    change archHilbertBit v.val d 1 = 0
    have he := hilbert_infinite_mul v.val d 1 1
    rw [one_mul] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  map_mul' := by
    intro a b
    funext v
    exact congrArg Multiplicative.ofAdd (hilbert_infinite_mul v.val d a b)

theorem quadratic_sign_size :
    Nat.card ((quadraticSigns d h) → Multiplicative (ZMod 2)) = 2^(quadraticSigns d h).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe, Fintype.card_multiplicative,ZMod.card]

include hσ in
theorem quadratic_global_norm (a : Kˣ) :
    ι a ∈ (hilbertNorm d h σ).range ↔ a ∈ quadraticNorms d :=
  quadratic_norm_local d h σ hσ a

include hσ in
theorem quadratic_sign_norm :
    (hilbertNorm d h σ).range.comap ι ≤ (quadraticSign d h).ker := by
  intro x hx
  obtain ⟨b,c,hb⟩ := (quadratic_global_norm d h σ hσ x).mp hx
  apply MonoidHom.mem_ker.mpr
  funext v
  apply congrArg Multiplicative.ofAdd
  apply (normBit_eq_zero _ _).mpr
  let f := algebraMap K v.val.Completion
  refine ⟨f b,f c,?_⟩
  change f b ^ 2 - f d.val * f c ^ 2 = f x.val
  rw [←map_pow,←map_pow,←map_mul,←map_sub,hb]

end SelmerRank.HigherRecord

