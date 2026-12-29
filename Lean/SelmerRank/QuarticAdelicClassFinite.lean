import SelmerRank.QuarticAdelicClassIdeals
import SelmerRank.QuarticActualAdelicMass

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option Elab.async false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem quarticAdelicDiagonal_factor (t : ∀ v : FinitePrime K,(LocalField v)ˣ)
    (ht : ∀ᶠ v in cofinite,t v=1∧(0:LocalField v)=0) :
    ∃ z : Kˣ,∃ u∈quarticAdelicU (K:=K),
      quarticAdelicUpper t (fun _=>0) ht=
        u*quarticClassDiagonal (quarticAdelicIdealClass t)*quarticAdelicDiagonal (quarticUpperPGL z 0) := by
  obtain ⟨z,hz⟩ := quarticAdelicIdeal_factor t (ht.mono fun _ hv=>hv.1)
  let c := quarticAdelicIdealClass t
  let r (v : FinitePrime K) : (LocalField v)ˣ :=
    t v/(Units.map (algebraMap K (LocalField v)).toMonoidHom z * quarticClassLocalDiagonal c v)
  have hr (v : FinitePrime K) : localValuation v (r v:LocalField v)=1 := by
    dsimp only [r]
    rw [Units.val_div_eq_div_val,Units.val_mul,Units.coe_map]
    change localValuation v ((t v:LocalField v)/(algebraMap K (LocalField v) (z:K)*
      (quarticClassLocalDiagonal c v:LocalField v)))=1
    rw [map_div₀,map_mul,←hz v,div_self ((localValuation v).ne_zero_iff.mpr (t v).ne_zero)]
  let f (v : FinitePrime K) := quarticUpperPGL (r v) (0:LocalField v)
  have hf (v : FinitePrime K) : f v∈localQuarticU v :=
    localQuarticUpper_mem v (r v) 0 (hr v) (by simp)
  let U : QuarticFiniteAdeles K := RestrictedProduct.mk f (Filter.Eventually.of_forall hf)
  refine ⟨z,U,hf,?_⟩
  ext v
  change quarticUpperPGL (t v) 0=
    quarticUpperPGL (r v) 0*quarticUpperPGL (quarticClassLocalDiagonal c v) 0*
      quarticAdelicDiagonal (quarticUpperPGL z 0) v
  rw [quarticAdelicDiagonal_upper_apply,map_zero,quarticUpperPGL_mul,quarticUpperPGL_mul,mul_zero,zero_add,mul_zero,add_zero]
  congr 1
  dsimp only [r]
  rw [←mul_assoc,mul_comm (_ * _) (_ / _),div_mul_cancel]

/-- The projective finite-adelic double class set is a quotient of the
ordinary finite ideal class group, using actual diagonal representatives. -/
theorem quarticAdelicClass_surjective :
    Function.Surjective (fun c : ClassGroup (𝓞 K)=>DoubleCoset.mk (quarticAdelicU (K:=K))
      (quarticAdelicDiagonal (K:=K)).range (quarticClassDiagonal c)) := by
  intro q
  let l : QuarticFiniteAdeles K := q.out
  obtain ⟨t,b,hb,u,hu,he⟩ := quarticAdelicUpper_decomp l
  obtain ⟨x,u',ht,hu',he'⟩ := quarticAdelicUpper_remove_shift t b hb
  obtain ⟨z,u'',hu'',he''⟩ := quarticAdelicDiagonal_factor t ht
  let c := quarticAdelicIdealClass t
  let φ := quarticAdelicDiagonal (K:=K)
  let U := quarticAdelicU (K:=K)
  let a := quarticUpperPGL z 0*quarticUpperPGL (1:Kˣ) x
  have hv : u*u'*u''∈U := U.mul_mem (U.mul_mem hu hu') hu''
  have hl : l=(u*u'*u'')*quarticClassDiagonal c*φ a := by
    rw [he,he',he'']
    unfold a
    rw [map_mul]
    dsimp only [φ,c]
    group
  refine ⟨c,?_⟩
  have h : DoubleCoset.mk U φ.range (quarticClassDiagonal c)=DoubleCoset.mk U φ.range l :=
    DoubleCoset.eq.mpr ⟨u*u'*u'',hv,φ a,⟨a,rfl⟩,hl⟩
  exact h.trans (DoubleCoset.out_eq' q)

theorem quarticAdelicClass_finite : Finite (QuarticAdelicClass K) :=
  Finite.of_surjective _ (quarticAdelicClass_surjective (K:=K))

def quarticAdelicChosenClass (q : QuarticAdelicClass K) : ClassGroup (𝓞 K) :=
  (quarticAdelicClass_surjective q).choose

def quarticAdelicNormalizedBeta (q : QuarticAdelicClass K) : QuarticFiniteAdeles K :=
  quarticClassDiagonal (quarticAdelicChosenClass q)

theorem quarticAdelicNormalizedBeta_spec (q : QuarticAdelicClass K) :
    DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
      (quarticAdelicNormalizedBeta q)=q :=
  (quarticAdelicClass_surjective q).choose_spec

theorem quarticAdelicNormalizedBeta_cover (l : QuarticFiniteAdeles K) :
    ∃ i : QuarticAdelicClass K,∃ u : quarticAdelicU (K:=K),∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,
      l=(u:QuarticFiniteAdeles K)*quarticAdelicNormalizedBeta i*quarticAdelicDiagonal g := by
  let i := DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range l
  have he : DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
      (quarticAdelicNormalizedBeta i)=DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range l :=
    quarticAdelicNormalizedBeta_spec i
  obtain ⟨u,hu,k,hk,h⟩ := DoubleCoset.eq.mp he
  obtain ⟨g,rfl⟩ := hk
  exact ⟨i,⟨u,hu⟩,g,h⟩

theorem quarticAdelicNormalizedBeta_unique (i i' : QuarticAdelicClass K)
    (h : ∃ u : quarticAdelicU (K:=K),∃ g : (PGL(Fin 2,K))ᵐᵒᵖ,
      quarticAdelicNormalizedBeta i'=(u:QuarticFiniteAdeles K)*quarticAdelicNormalizedBeta i*quarticAdelicDiagonal g) :
    i=i' := by
  obtain ⟨u,g,h⟩ := h
  have he : DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
      (quarticAdelicNormalizedBeta i)=DoubleCoset.mk (quarticAdelicU (K:=K)) (quarticAdelicDiagonal (K:=K)).range
        (quarticAdelicNormalizedBeta i') :=
    DoubleCoset.eq.mpr ⟨u.val,u.property,quarticAdelicDiagonal g,⟨g,rfl⟩,h⟩
  exact (quarticAdelicNormalizedBeta_spec i).symm.trans (he.trans (quarticAdelicNormalizedBeta_spec i'))

end SelmerRank
