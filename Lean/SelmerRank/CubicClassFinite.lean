import SelmerRank.CubicUpperShifts
import SelmerRank.QuarticAdelicClassIdeals
import SelmerRank.CubicActualAdelicMass

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

def cubicClassDiagonal (p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K)) : CubicFiniteAdeles K :=
  RestrictedProduct.mk (fun v =>
    cubicUpperPGL (quarticClassLocalDiagonal p.1 v) (quarticClassLocalDiagonal p.2 v) 0 0 0) (by
      filter_upwards [quarticClassLocalDiagonal_cofinite p.1,quarticClassLocalDiagonal_cofinite p.2]
        with v h₁ h₂
      rw [h₁.1,h₂.1,cubicUpperPGL_one]
      exact (localCubicU v).one_mem)

theorem cubicDiagonal_factor (t : ∀ v : FinitePrime K, (LocalField v)ˣ)
    (ht : ∀ᶠ v in cofinite, t v = 1) :
    ∃ a : Kˣ, ∀ v : FinitePrime K, ∃ w : (LocalField v)ˣ, localValuation v w.val = 1 ∧
      t v = Units.map (algebraMap K (LocalField v)).toMonoidHom a *
        quarticClassLocalDiagonal (quarticAdelicIdealClass t) v * w := by
  obtain ⟨a,ha⟩ := quarticAdelicIdeal_factor t ht
  refine ⟨a,fun v => ?_⟩
  let u := Units.map (algebraMap K (LocalField v)).toMonoidHom a *
    quarticClassLocalDiagonal (quarticAdelicIdealClass t) v
  refine ⟨t v / u,?_,by change t v = u * (t v / u); rw [mul_comm,div_mul_cancel]⟩
  rw [Units.val_div_eq_div_val,map_div₀]
  have he : localValuation v u.val = localValuation v (t v).val := by
    rw [ha v]
    exact map_mul (localValuation v) _ _
  rw [he,div_self ((localValuation v).ne_zero_iff.mpr (t v).ne_zero)]

theorem cubicClassDiagonal_cover (l : CubicFiniteAdeles K) :
    ∃ p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K), ∃ u ∈ cubicAdelicU, ∃ g : (PGL(Fin 3,K))ᵐᵒᵖ,
      l = u * cubicClassDiagonal p * cubicAdelicDiagonal g := by
  choose s t b c d u hu he hunit using fun v => localCubicUpper_decomp v (l v)
  have h := l.eventually.mono fun v hv => hunit v hv
  obtain ⟨g,hg⟩ := cubicUpper_remove_shifts s t b c d h
  obtain ⟨a,ha⟩ := cubicDiagonal_factor s (h.mono fun _ hv => hv.1)
  obtain ⟨r,hr⟩ := cubicDiagonal_factor t (h.mono fun _ hv => hv.2.1)
  let p := (quarticAdelicIdealClass s, quarticAdelicIdealClass t)
  let γ := cubicUpperPGL a r 0 0 0 * g
  let w := l * (cubicClassDiagonal p * cubicAdelicDiagonal γ)⁻¹
  refine ⟨p,w,?_,γ,by unfold w; group⟩
  intro v
  obtain ⟨u',hu',hu''⟩ := hg v
  obtain ⟨x,hx,hx'⟩ := ha v
  obtain ⟨y,hy,hy'⟩ := hr v
  let D := cubicUpperPGL x y 0 0 0
  have hD : D ∈ localCubicU v := localCubicUpper_mem v x y 0 0 0 hx hy
    (by simp) (by simp) (by simp)
  have hdiag : cubicUpperPGL (s v) (t v) 0 0 0 =
      D * cubicClassDiagonal p v * cubicAdelicDiagonal (cubicUpperPGL a r 0 0 0) v := by
    change _ = cubicUpperPGL x y 0 0 0 *
      cubicUpperPGL (quarticClassLocalDiagonal p.1 v) (quarticClassLocalDiagonal p.2 v) 0 0 0 * _
    rw [cubicAdelicDiagonal_upper_apply,cubicUpperPGL_mul,cubicUpperPGL_mul,hx',hy']
    simp [p,mul_assoc]
  change l v * (cubicClassDiagonal p v * cubicAdelicDiagonal γ v)⁻¹ ∈ localCubicU v
  rw [he v,hu'',hdiag,show γ = cubicUpperPGL a r 0 0 0 * g from rfl,map_mul]
  change u v * (u' * (D * cubicClassDiagonal p v * cubicAdelicDiagonal (cubicUpperPGL a r 0 0 0) v) *
      cubicAdelicDiagonal g v) * (cubicClassDiagonal p v *
        (cubicAdelicDiagonal (cubicUpperPGL a r 0 0 0) v * cubicAdelicDiagonal g v))⁻¹ ∈ localCubicU v
  convert (localCubicU v).mul_mem (hu v) ((localCubicU v).mul_mem hu' hD) using 1
  group

theorem cubicAdelicClass_surjective :
    Function.Surjective (fun p : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) =>
      DoubleCoset.mk (cubicAdelicU (K := K)) (cubicAdelicDiagonal (K := K)).range
        (cubicClassDiagonal p)) := by
  intro q
  obtain ⟨p,u,hu,g,h⟩ := cubicClassDiagonal_cover q.out
  have he : DoubleCoset.mk (cubicAdelicU (K := K)) (cubicAdelicDiagonal (K := K)).range
      (cubicClassDiagonal p) = DoubleCoset.mk (cubicAdelicU (K := K))
        (cubicAdelicDiagonal (K := K)).range q.out :=
    DoubleCoset.eq.mpr ⟨u,hu,cubicAdelicDiagonal g,⟨g,rfl⟩,h⟩
  exact ⟨p,he.trans (DoubleCoset.out_eq' q)⟩

theorem cubicAdelicClass_finite : Finite (CubicAdelicClass K) :=
  Finite.of_surjective _ (cubicAdelicClass_surjective (K := K))

/-- Select just one pair of diagonal ideals per double class. -/
def cubicAdelicChosenClass (q : CubicAdelicClass K) : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) :=
  (cubicAdelicClass_surjective q).choose

def cubicAdelicNormalizedBeta (q : CubicAdelicClass K) : CubicFiniteAdeles K :=
  cubicClassDiagonal (cubicAdelicChosenClass q)

theorem cubicAdelicNormalizedBeta_spec (q : CubicAdelicClass K) :
    DoubleCoset.mk (cubicAdelicU (K := K)) (cubicAdelicDiagonal (K := K)).range
      (cubicAdelicNormalizedBeta q) = q :=
  (cubicAdelicClass_surjective q).choose_spec

theorem cubicAdelicNormalizedBeta_cover (l : CubicFiniteAdeles K) :
    ∃ i : CubicAdelicClass K, ∃ u : cubicAdelicU (K := K), ∃ g : (PGL(Fin 3,K))ᵐᵒᵖ,
      l = (u : CubicFiniteAdeles K) * cubicAdelicNormalizedBeta i * cubicAdelicDiagonal g := by
  let q := DoubleCoset.mk (cubicAdelicU (K := K)) (cubicAdelicDiagonal (K := K)).range l
  obtain ⟨u,hu,_,⟨g,rfl⟩,he⟩ := DoubleCoset.eq.mp (cubicAdelicNormalizedBeta_spec q)
  exact ⟨q,⟨u,hu⟩,g,he⟩

theorem cubicAdelicNormalizedBeta_unique (i j : CubicAdelicClass K)
    (h : ∃ u : cubicAdelicU (K := K), ∃ g : (PGL(Fin 3,K))ᵐᵒᵖ,
      cubicAdelicNormalizedBeta j = (u : CubicFiniteAdeles K) * cubicAdelicNormalizedBeta i *
        cubicAdelicDiagonal g) : i = j := by
  obtain ⟨u,g,he⟩ := h
  rw [← cubicAdelicNormalizedBeta_spec i,← cubicAdelicNormalizedBeta_spec j]
  exact DoubleCoset.eq.mpr ⟨u.val,u.property,cubicAdelicDiagonal g,⟨g,rfl⟩,he⟩

end SelmerRank
