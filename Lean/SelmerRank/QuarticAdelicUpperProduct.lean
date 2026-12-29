import SelmerRank.QuarticAdelicUpper
import SelmerRank.FinitePlaceVectorApproximation

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {F E : Type} [Field F] [Field E]

theorem quarticUpperGL_map (φ : F→+*E) (t : Fˣ) (b : F) :
    GeneralLinearGroup.map φ (quarticUpperGL t b)=quarticUpperGL (Units.map φ.toMonoidHom t) (φ b) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarticUpperGL]

variable {K : Type} [Field K] [NumberField K]

theorem quarticAdelicDiagonal_upper_apply (t : Kˣ) (b : K) (v : FinitePrime K) :
    quarticAdelicDiagonal (quarticUpperPGL t b) v=
      quarticUpperPGL (Units.map (algebraMap K (LocalField v)).toMonoidHom t)
        (algebraMap K (LocalField v) b) := by
  rw [quarticAdelicDiagonal_apply,quarticUpperPGL,rationalQuarticLocalMap_mk,quarticUpperGL_map]
  rfl

def quarticAdelicUpper (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (b : ∀ v : FinitePrime K,LocalField v) (hb : ∀ᶠ v in cofinite,t v=1∧b v=0) :
    QuarticFiniteAdeles K :=
  RestrictedProduct.mk (fun v=>quarticUpperPGL (t v) (b v))
    (hb.mono fun v hv=>by rw [hv.1,hv.2,quarticUpperPGL_one]; exact (localQuarticU v).one_mem)

theorem quarticAdelicUpper_apply (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (b : ∀ v : FinitePrime K,LocalField v) (hb : ∀ᶠ v in cofinite,t v=1∧b v=0) (v : FinitePrime K) :
    quarticAdelicUpper t b hb v=quarticUpperPGL (t v) (b v) := rfl

theorem quarticAdelicUpper_decomp (l : QuarticFiniteAdeles K) :
    ∃ (t : ∀ v : FinitePrime K,(LocalField v)ˣ) (b : ∀ v : FinitePrime K,LocalField v)
      (hb : ∀ᶠ v in cofinite,t v=1∧b v=0),∃ u∈quarticAdelicU (K:=K),
      l=u*quarticAdelicUpper t b hb := by
  choose t b u hu he htb using fun v : FinitePrime K=>localQuarticUpper_decomp v (l v)
  have hb : ∀ᶠ v in cofinite,t v=1∧b v=0 := l.eventually.mono fun v hv=>htb v hv
  let U : QuarticFiniteAdeles K := RestrictedProduct.mk u (Filter.Eventually.of_forall hu)
  refine ⟨t,b,hb,U,hu,?_⟩
  ext v
  exact he v

theorem localUpper_approximation (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (b : ∀ v : FinitePrime K,LocalField v) (hb : ∀ᶠ v in cofinite,t v=1∧b v=0) :
    ∃ x : K,∀ v : FinitePrime K,localValuation v
      ((b v-algebraMap K (LocalField v) x)/(t v:LocalField v))≤1 := by
  let S := (eventually_cofinite.mp hb).toFinset
  have hS : ∀ v∉S,t v=1∧b v=0 := by
    intro v hv
    by_contra h
    exact hv ((eventually_cofinite.mp hb).mem_toFinset.mpr h)
  let n (v : S) := (-(localValuation v.val (t v.val:LocalField v.val)).log).toNat
  obtain ⟨x,hx,hx'⟩ := finitePlaceVector_approximation S 1 n (fun v _=>b v.val)
  refine ⟨x 0,fun v=>?_⟩
  by_cases hv : v∈S
  · have he := hx' ⟨v,hv⟩ (0:Fin 1)
    have ht : localValuation v (t v:LocalField v)≠0 := (localValuation v).ne_zero_iff.mpr (t v).ne_zero
    have hval : residueThreshold (n ⟨v,hv⟩)≤localValuation v (t v:LocalField v) := by
      rw [residueThreshold,←WithZero.exp_log ht]
      apply WithZero.exp_le_exp.mpr
      dsimp [n]
      omega
    rw [map_div₀]
    apply (div_le_one₀ ((localValuation v).pos_iff.mpr (t v).ne_zero)).mpr
    have hn : b v-algebraMap K (LocalField v) (x 0)=-(algebraMap K (LocalField v) (x 0)-b v) := by ring
    rw [hn,(localValuation v).map_neg]
    exact he.trans hval
  · rw [(hS v hv).1,(hS v hv).2,Units.val_one,div_one,zero_sub,(localValuation v).map_neg]
    exact hx v hv 0

theorem quarticAdelicUpper_remove_shift (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (b : ∀ v : FinitePrime K,LocalField v) (hb : ∀ᶠ v in cofinite,t v=1∧b v=0) :
    ∃ (x : K) (u : QuarticFiniteAdeles K) (ht : ∀ᶠ v in cofinite,t v=1∧(0:LocalField v)=0),
      u∈quarticAdelicU (K:=K) ∧ quarticAdelicUpper t b hb=
        u*quarticAdelicUpper t (fun _=>0) ht*quarticAdelicDiagonal (quarticUpperPGL (1:Kˣ) x) := by
  obtain ⟨x,hx⟩ := localUpper_approximation t b hb
  let c (v : FinitePrime K) := (b v-algebraMap K (LocalField v) x)/(t v:LocalField v)
  let f (v : FinitePrime K) := quarticUpperPGL (1:(LocalField v)ˣ) (c v)
  have hf (v : FinitePrime K) : f v∈localQuarticU v := by
    apply localQuarticUpper_mem v _ _ (by simp)
    exact hx v
  let u : QuarticFiniteAdeles K := RestrictedProduct.mk f (Filter.Eventually.of_forall hf)
  let ht : ∀ᶠ v in cofinite,t v=1∧(0:LocalField v)=0 := hb.mono fun v h=>⟨h.1,rfl⟩
  refine ⟨x,u,ht,hf,?_⟩
  ext v
  change quarticUpperPGL (t v) (b v)=
    quarticUpperPGL 1 (c v)*quarticUpperPGL (t v) 0*
      quarticAdelicDiagonal (quarticUpperPGL (1:Kˣ) x) v
  rw [quarticAdelicDiagonal_upper_apply,map_one,quarticUpperPGL_mul,quarticUpperPGL_mul,
    mul_one,one_mul,Units.val_one,one_mul]
  congr 1
  dsimp [c]
  field_simp [(t v).ne_zero]
  ring

end SelmerRank
