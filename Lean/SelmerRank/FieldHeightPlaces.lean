import SelmerRank.ContactFiniteness
import Mathlib.NumberTheory.NumberField.Completion.Ramification

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical NumberField Topology

namespace SelmerRank

variable {F : Type} [Field F] [NumberField F] {I : Type} [Finite I]

def archVectorMax (v : InfinitePlace F) (x : I → F) : ℝ := ⨆ i, v (x i)

def finiteVectorMax (v : FinitePrime F) (x : I → F) : ℝ :=
  ⨆ i, FinitePlace.equivHeightOneSpectrum.symm v (x i)

omit [NumberField F] in
theorem archVectorMax_pos (v : InfinitePlace F) {x : I → F} (hx : x ≠ 0) :
    0 < archVectorMax v x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact (v.val.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)

theorem finiteVectorMax_pos (v : FinitePrime F) {x : I → F} (hx : x ≠ 0) :
    0 < finiteVectorMax v x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ((FinitePlace.equivHeightOneSpectrum.symm v).val.pos hi).trans_le
    (Finite.le_ciSup_of_le i le_rfl)

theorem finiteVectorMax_finiteMulSupport {x : I → F} (hx : x ≠ 0) :
    (fun v : FinitePrime F => finiteVectorMax v x).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hx)
  have h : (fun v : FinitePlace F => ⨆ i : {j // x j ≠ 0}, v (x i)).HasFiniteMulSupport := by
    fun_prop (disch := grind)
  have he : (fun v : FinitePrime F => finiteVectorMax v x) =
      (fun v : FinitePlace F => ⨆ i : {j // x j ≠ 0}, v (x i)) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    change (⨆ i, FinitePlace.equivHeightOneSpectrum.symm v (x i)) =
      (⨆ i : {j // x j ≠ 0}, FinitePlace.equivHeightOneSpectrum.symm v (x i))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    let : Nonempty I := ⟨i⟩
    refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun j => Finite.le_ciSup_of_le j.val le_rfl)
    rcases eq_or_ne (x j) 0 with hz|hz
    · rw [hz,map_zero]
      exact ((FinitePlace.equivHeightOneSpectrum.symm v).val.nonneg _).trans
        (Finite.le_ciSup_of_le ⟨i,hi⟩ le_rfl)
    · exact Finite.le_ciSup_of_le ⟨j,hz⟩ le_rfl
  rw [he]
  exact h.comp_of_injective FinitePlace.equivHeightOneSpectrum.symm.injective

theorem finiteVectorLog_finiteSupport {x : I → F} (hx : x ≠ 0) :
    (fun v : FinitePrime F => Real.log (finiteVectorMax v x)).HasFiniteSupport := by
  apply (finiteVectorMax_finiteMulSupport hx).subset
  intro v hv
  by_contra hn
  have he : finiteVectorMax v x = 1 := by simpa [Function.mulSupport] using hn
  exact hv (by simp [he])

theorem logHeight_places {x : I → F} (hx : x ≠ 0) :
    Height.logHeight x =
      (∑ v : InfinitePlace F, (v.mult:ℝ)*Real.log (archVectorMax v x)) +
      ∑ᶠ v : FinitePrime F, Real.log (finiteVectorMax v x) := by
  rw [Height.logHeight_eq_log_mulHeight,NumberField.mulHeight_eq hx]
  change Real.log ((∏ v : InfinitePlace F, (archVectorMax v x)^v.mult) *
    (∏ᶠ v : FinitePlace F, ⨆ i, v (x i))) = _
  have he : (∏ᶠ v : FinitePlace F, ⨆ i, v (x i)) =
      ∏ᶠ v : FinitePrime F, finiteVectorMax v x :=
    (finprod_comp_equiv (f:=fun v : FinitePlace F => ⨆ i, v (x i)) FinitePlace.equivHeightOneSpectrum.symm).symm
  rw [he]
  have hA : 0 < ∏ v : InfinitePlace F, (archVectorMax v x)^v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (archVectorMax_pos v hx) _)
  have hF : 0 < ∏ᶠ v : FinitePrime F, finiteVectorMax v x := by
    have hf := finiteVectorMax_finiteMulSupport hx
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=hf.toFinset) (fun v hv => hf.mem_toFinset.mpr hv)]
    exact Finset.prod_pos (fun v _ => finiteVectorMax_pos v hx)
  rw [Real.log_mul hA.ne' hF.ne',Real.log_finprod (fun v => finiteVectorMax_pos v hx)]
  congr 1
  rw [Real.log_prod (fun v _ => (pow_pos (archVectorMax_pos v hx) _).ne')]
  simp [Real.log_pow]

end SelmerRank
