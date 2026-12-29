import SelmerRank.CubicUpper

set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding MeasureTheory Set
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicSiegel
variable {K : Type} [Field K] [NumberField K]

def parabolic (K : Type) [Field K] : Subgroup (CubicArchGroup K) where
  carrier := {g | ∀ v, ∃ (r s : v.Completionˣ) (x y z : v.Completion), g v = upper r s x y z}
  one_mem' := fun _ => ⟨1,1,0,0,0,upper_one⟩
  mul_mem' := by
    intro g h hg hh v
    obtain ⟨r,s,x,y,z,hg⟩ := hg v
    obtain ⟨a,b,u,v',w,hh⟩ := hh v
    rw [Pi.mul_apply,hg,hh]
    exact ⟨_,_,_,_,_,upper_mul _ _ _ _ _ _ _ _ _ _⟩
  inv_mem' := by
    intro g hg v
    obtain ⟨r,s,x,y,z,hg⟩ := hg v
    rw [Pi.inv_apply,hg]
    exact ⟨_,_,_,_,_,upper_inv _ _ _ _ _⟩

theorem unipotent_mem (x y z : RealCoords K) : unipotent x y z ∈ parabolic K :=
  fun _ => ⟨_,_,_,_,_,upper_unip _ _ _⟩

omit [NumberField K] in
theorem torus_mem (i j : ℕ) : torus i j ∈ parabolic K :=
  fun _ => ⟨_,_,_,_,_,upper_split _ _⟩

/-- For a scalar multiple of an orthogonal or unitary matrix each
row and column through a fixed diagonal entry have equal squared norm. -/
def CompactRows (C : Subgroup (CubicArchGroup K)) : Prop :=
  ∀ g ∈ C, ∀ (v : InfinitePlace K) (A : GL (Fin 3) v.Completion),
    g v = op (ProjGenLinGroup.mk A) → ∀ i : Fin 3,
      (∑ j, ‖A.val i j‖^2) = ∑ j, ‖A.val j i‖^2

omit [NumberField K] in
theorem torus_commute (C : Subgroup (CubicArchGroup K)) (hC : CompactRows C)
    (i j : ℕ) (g : CubicArchGroup K) (hg : g ∈ parabolic K) (hk : g ∈ C) :
    Commute (torus i j) g := by
  change torus i j * g = g * torus i j
  funext v
  obtain ⟨a,b,x,y,z,he⟩ := hg v
  have hh := hC g hk v (upperGL a b x y z) he
  have h₀ : ‖a.val‖^2+‖x‖^2+‖z‖^2=‖a.val‖^2 := by
    simpa [upperGL,Fin.sum_univ_three] using hh 0
  have hx : x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z‖])
  have hz : z = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x‖])
  have h₁ : ‖b.val‖^2+‖y‖^2=‖b.val‖^2 := by
    simpa [upperGL,Fin.sum_univ_three,hx] using hh 1
  have hy : y = 0 := norm_eq_zero.mp (by nlinarith)
  rw [Pi.mul_apply,Pi.mul_apply,he,hx,hy,hz]
  have heq := upper_contract (scale v i) (scale v j) a b 0 0 0
  simp only [mul_zero] at heq
  have heq' := congrArg (fun w => torus i j v * w) heq
  simpa only [torus,←mul_assoc,mul_inv_cancel,one_mul] using heq'.symm

def contract (p : CubicArchGroup K × ℝ × ℝ) : CubicArchGroup K :=
  fun v => upper (quarticNonzeroUnit (entry (p.1 v).unop 0 0))
    (quarticNonzeroUnit (entry (p.1 v).unop 1 1))
    (quarticArchReal v p.2.1 * entry (p.1 v).unop 0 1)
    (quarticArchReal v p.2.2 * entry (p.1 v).unop 1 2)
    (quarticArchReal v (p.2.1*p.2.2) * entry (p.1 v).unop 0 2)

omit [NumberField K] in
theorem contract_torus (g : CubicArchGroup K) (hg : g ∈ parabolic K) (i j : ℕ) :
    contract (g,(4:ℝ)⁻¹^i,(4:ℝ)⁻¹^j) = (torus i j)⁻¹ * g * torus i j := by
  funext v
  obtain ⟨r,s,x,y,z,h⟩ := hg v
  have hu (w : v.Completionˣ) : quarticNonzeroUnit w.val = w :=
    Units.ext (quarticNonzeroUnit_val w.ne_zero)
  obtain ⟨h₀,h₁,hx,hy,hz⟩ := upper_entries r s x y z
  simp only [contract,torus,Pi.mul_apply,Pi.inv_apply,h,h₀,h₁,hx,hy,hz,hu,
    upper_contract,Units.val_inv_eq_inv_val,Units.val_mul,scale_val,inv_pow,map_mul,map_inv₀,mul_inv]

omit [NumberField K] in
theorem contract_continuousOn :
    ContinuousOn (contract (K:=K))
      ((parabolic K : Set (CubicArchGroup K)) ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := ((parabolic K : Set (CubicArchGroup K)) ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  apply continuous_pi
  intro v
  let e := fun i j (p : S) => entry (p.val.1 v).unop i j
  have he (i j) : Continuous (e i j) :=
    (entry_continuous i j).comp (opHomeomorph.symm.continuous.comp
      ((continuous_apply v).comp (continuous_fst.comp continuous_subtype_val)))
  have h₁ : Continuous (fun p : S => quarticArchReal v p.val.2.1) :=
    (quarticArchReal_isometry v).continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have h₂ : Continuous (fun p : S => quarticArchReal v p.val.2.2) :=
    (quarticArchReal_isometry v).continuous.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have h₃ : Continuous (fun p : S => quarticArchReal v (p.val.2.1*p.val.2.2)) := by
    simp only [map_mul]
    exact h₁.mul h₂
  have h₀ (i : Fin 3) (hi : i=0 ∨ i=1) :
      Continuous (fun p : S => (quarticNonzeroUnit (e i i p)).val) := by
    refine (he i i).congr ?_
    intro p
    have hp : p.val.1 ∈ parabolic K := p.property.1
    obtain ⟨a,b,x,y,z,h⟩ := hp v
    apply Eq.symm
    apply quarticNonzeroUnit_val
    unfold e
    rw [h]
    rcases hi with rfl|rfl
    · rw [(upper_entries a b x y z).1]
      exact a.ne_zero
    · rw [(upper_entries a b x y z).2.1]
      exact b.ne_zero
  exact upper_continuous (fun p : S => quarticNonzeroUnit (e 0 0 p))
    (fun p : S => quarticNonzeroUnit (e 1 1 p)) _ _ _ (h₀ 0 (.inl rfl)) (h₀ 1 (.inr rfl))
    (h₁.mul (he 0 1)) (h₂.mul (he 1 2)) (h₃.mul (he 0 2))

/-- Haar decay on the two-parameter bands for the number-field split torus. -/
theorem cubicArchBand_volume (Ω : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hC : CompactRows C) :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ i j,
      cubicArchHaarMeasure K (siegelBand Ω (torus i j) C) ≤
        V * (2:ℝ≥0∞)⁻¹^cubicBandExponent (Module.finrank ℚ K) i j := by
  let L := Icc (0:ℝ) 1
  have hL : IsCompact L := isCompact_Icc
  have hD := (hc.prod (hL.prod hL)).image_of_continuousOn
    (contract_continuousOn.mono (Set.prod_mono hΩ (Set.Subset.refl _)))
  apply siegelBand_volume (parabolic K) C Ω _ hΩ hc hk hD torus_mem (torus_commute C hC)
    _ unipotent_mem
  intro i j g hg
  have hx (k : ℕ) : (4:ℝ)⁻¹^k ∈ L :=
    ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
  exact ⟨_,⟨hg,hx i,hx j⟩,contract_torus g (hΩ hg) i j⟩


def translatedBand (δ : CubicArchGroup K) (Ω : Set (CubicArchGroup K))
    (C : Subgroup (CubicArchGroup K)) (i j : ℕ) : Set (CubicArchGroup K) :=
  δ • siegelBand Ω (torus i j) C

/-- Weighted cusp contribution on a single rational translate. The
coefficient box and forbidden-pattern exclusion are required only on
the support. The volume constant is uniform in the translate and weights. -/
theorem cubicArchBand_tail (Ω : Set (CubicArchGroup K)) (C : Subgroup (CubicArchGroup K))
    (hc : IsCompact Ω) (hΩ : Ω ⊆ (parabolic K : Set (CubicArchGroup K)))
    (hk : IsCompact (C : Set (CubicArchGroup K))) (hC : CompactRows C) :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ (δ : CubicArchGroup K)
      (w : CubicArchGroup K → TernaryCubic K → ℝ≥0∞)
      (γ : GL (Fin 3) K) (I : Fin 10 → IntegralContent K) (a : Fin 10 → Kˣ)
      (Z B : ℝ), 0 < Z → 1 ≤ B →
      (∀ i j, ∀ g ∈ translatedBand δ Ω C i j, ∀ f, w g f ≠ 0 →
        w g f ≤ 1 ∧ (f.transform γ.val).CuspGood ∧
        ∀ l : Fin 10, let y := (a l:K)*(f.transform γ.val).coordinates l
        y ∈ ((I l).val:NFFractionalIdeal K) ∧
        ‖mixedEmbedding K y‖ ≤ B*Z^(1/(12*(Module.finrank ℚ K:ℝ)))*
          cubicSplitWeight (4^i) (4^j) l) →
      ∀ J : ℕ, (∫⁻ g in rankTwoBandTail (translatedBand δ Ω C) J, ∑' f, w g f
        ∂cubicArchHaarMeasure K) ≤
        ENNReal.ofReal (cubicCuspConstant K B * Z^(5/6:ℝ)) * V * (2:ℝ≥0∞)⁻¹^J * 8 := by
  obtain ⟨V,hV,h⟩ := cubicArchBand_volume Ω C hc hΩ hk hC
  refine ⟨V,hV,?_⟩
  intro δ w γ I a Z B hZ hB hS J
  refine cubicDyadicTSumTail_bound (cubicArchHaarMeasure K) (translatedBand δ Ω C)
    w γ I a Z B hZ hB V ?_ hS J
  intro i j
  rw [translatedBand,measure_smul]
  exact h i j

end SelmerRank.CubicSiegel
