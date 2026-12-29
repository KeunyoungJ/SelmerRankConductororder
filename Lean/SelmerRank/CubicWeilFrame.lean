import SelmerRank.CubicWeilArrow
import SelmerRank.LocalIntegerCartan
import SelmerRank.LocalConstrainedPairCoset
import SelmerRank.QuarticAdelicClassIdeals

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
open Matrix NumberField Filter
open scoped Classical MatrixGroups NumberField nonZeroDivisors

namespace SelmerRank.CubicWeilFinite

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

section Diagonal
variable {F : Type} [Field F]

def diag (t : Fin m → Fˣ) : GL (Fin m) F :=
  ⟨Matrix.diagonal (fun i => (t i).val), Matrix.diagonal (fun i => ((t i)⁻¹).val),
    by rw [Matrix.diagonal_mul_diagonal]; simp,
    by rw [Matrix.diagonal_mul_diagonal]; simp⟩

theorem diag_val (t : Fin m → Fˣ) :
    (diag t).val = Matrix.diagonal (fun i => (t i).val) := rfl

theorem diag_inv_val (t : Fin m → Fˣ) :
    ((diag t)⁻¹).val = Matrix.diagonal (fun i => ((t i)⁻¹).val) := rfl

theorem diag_one : diag (fun _ : Fin m => (1:Fˣ)) = 1 := by
  apply Units.ext
  rw [diag_val,Units.val_one]
  rfl

theorem diag_scale (t : Fin m → Fˣ) (a : Fˣ) :
    diag (fun i => a*t i) = GeneralLinearGroup.scalar (Fin m) a * diag t := by
  apply Units.ext
  rw [diag_val,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diag_val,
    Matrix.diagonal_mul_diagonal]
  rfl

end Diagonal

abbrev Data (m : ℕ) (K : Type) [Field K] [NumberField K] := ∀ v : FinitePrime K, Fin m → (LocalField v)ˣ

/-- Local generators of the coordinate ideals, chosen equal to one almost everywhere. -/
structure Frame (A : Ideals m K) (t : Data m K) : Prop where
  value : ∀ v i, localValuation v (t v i).val = WithZero.exp (-FractionalIdeal.count K v (A i).val)
  finite : ∀ᶠ v in cofinite, t v = 1

def canonical (A : Ideals m K) : Data m K := fun v i =>
  Units.mk0 (localUniformizerIntPow v (FractionalIdeal.count K v (A i).val))
    (localUniformizerIntPow_ne_zero v _)

theorem canonical_frame (A : Ideals m K) : Frame A (canonical A) := by
  refine ⟨fun v _ => localUniformizerIntPow_value v _,?_⟩
  have h : ∀ᶠ v in cofinite, ∀ i, FractionalIdeal.count K v (A i).val = 0 :=
    eventually_all.mpr fun i => FractionalIdeal.finite_factors _
  filter_upwards [h] with v hv
  funext i
  apply Units.ext
  simp [canonical,hv,localUniformizerIntPow]

def relative (s t : Data m K) (γ : GL (Fin m) K) (v : FinitePrime K) : GL (Fin m) (LocalField v) :=
  (diag (s v))⁻¹ * GeneralLinearGroup.map (algebraMap K (LocalField v)) γ * diag (t v)

theorem relative_apply (s t : Data m K) (γ : GL (Fin m) K) (v : FinitePrime K) (i j : Fin m) :
    (relative s t γ v).val i j =
      (s v i).val⁻¹ * algebraMap K (LocalField v) (γ.val i j) * (t v j).val := by
  rw [relative,Units.val_mul,Units.val_mul,diag_val,diag_inv_val,Matrix.mul_diagonal,
    Matrix.diagonal_mul,GeneralLinearGroup.map_apply,Units.val_inv_eq_inv_val]

theorem relative_inv (s t : Data m K) (γ : GL (Fin m) K) (v : FinitePrime K) :
    relative t s γ⁻¹ v = (relative s t γ v)⁻¹ := by
  unfold relative
  rw [map_inv]
  group

variable {A B : Ideals m K} {s t : Data m K} {γ : GL (Fin m) K}

theorem maps_iff_relative (hs : Frame A s) (ht : Frame B t) :
    Maps A B γ ↔ ∀ (v : FinitePrime K) i j, localValuation v ((relative s t γ v).val i j) ≤ 1 := by
  rw [Maps,show (∀ (v : FinitePrime K) i j, localValuation v ((relative s t γ v).val i j) ≤ 1) ↔
    (∀ i j (v : FinitePrime K), localValuation v ((relative s t γ v).val i j) ≤ 1)
    from ⟨fun h i j v => h v i j,fun h v i j => h i j v⟩]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [fractionalIdeal_mem_iff_orders _ (A i / B j).ne_zero]
  by_cases h : γ.val i j = 0
  · simp [relative_apply,h]
  rw [or_iff_right h]
  refine forall_congr' fun v => ?_
  rw [relative_apply,map_mul,map_mul,map_inv₀,hs.value,ht.value,
    localValuation_algebraMap_exp v h,← WithZero.exp_neg,← WithZero.exp_add,← WithZero.exp_add,
    ← WithZero.exp_zero,WithZero.exp_le_exp,div_eq_mul_inv,Units.val_mul,
    FractionalIdeal.count_mul K v (A i).ne_zero ((B j)⁻¹).ne_zero,Units.val_inv_eq_inv_val,
    FractionalIdeal.count_inv]
  omega

private theorem integral_det (v : FinitePrime K) (G : GL (Fin m) (LocalField v))
    (h : ∀ i j, localValuation v (G.val i j) ≤ 1) : localValuation v G.val.det ≤ 1 := by
  let g : Matrix (Fin m) (Fin m) (LocalIntegers v) := fun i j => ⟨G.val i j,h i j⟩
  have hg : localValuation v ((LocalIntegers v).subtype g.det) ≤ 1 := g.det.property
  rw [(LocalIntegers v).subtype.map_det] at hg
  exact hg

theorem localGL_iff_both (v : FinitePrime K) (G : GL (Fin m) (LocalField v)) :
    localGL v G.val ↔ (∀ i j, localValuation v (G.val i j) ≤ 1) ∧
      ∀ i j, localValuation v ((G⁻¹).val i j) ≤ 1 := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rw [GeneralLinearGroup.coe_inv]
    exact (localGL_inv v h).1
  · rintro ⟨h,h'⟩
    refine ⟨h,le_antisymm (integral_det v G h) ?_⟩
    have hd := integral_det v G⁻¹ h'
    calc
      1 = localValuation v G.val.det * localValuation v (G⁻¹).val.det := by
        rw [← map_mul,← Matrix.det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.det_one,map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le hd

theorem arrow_iff_relative (hs : Frame A s) (ht : Frame B t) :
    Arrow A B γ ↔ ∀ v, localGL v (relative s t γ v).val := by
  rw [Arrow,maps_iff_relative hs ht,maps_iff_relative ht hs,← forall_and]
  exact forall_congr' fun v => by rw [localGL_iff_both,relative_inv]


/-- Outside a finite set, the relative matrix is itself integral. -/
theorem relative_cofinite (hs : Frame A s) (ht : Frame B t) (g : GL (Fin m) K) :
    ∀ᶠ v in cofinite, localGL v (relative s t g v).val := by
  have h (G : GL (Fin m) K) : ∀ᶠ v : FinitePrime K in cofinite, ∀ i j,
      localValuation v (algebraMap K (LocalField v) (G.val i j)) ≤ 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [coeffOrder_cofinite (G.val i j)] with v hv
    by_cases h₀ : G.val i j = 0
    · simp [h₀]
    · rw [localValuation_algebraMap_exp v h₀,hv,neg_zero,WithZero.exp_zero]
  filter_upwards [hs.finite,ht.finite,h g,h g⁻¹] with v hs' ht' h₁ h₂
  rw [localGL_iff_both,← relative_inv]
  constructor
  · intro i j
    simpa [relative_apply,hs',ht'] using h₁ i j
  · intro i j
    simpa [relative_apply,hs',ht'] using h₂ i j

abbrev Cl (K : Type) [Field K] [NumberField K] := ClassGroup (𝓞 K)

def rep (c : Cl K) : IdealUnit K := FractionalIdeal.mk0 K (chosenContent c)

theorem rep_class (c : Cl K) : ClassGroup.mk K (rep c) = c := by
  rw [rep,ClassGroup.mk_mk0,chosenContent_class]

def dilate (A : Ideals m K) (c : Cl K) : Ideals m K := fun i => rep c * A i

def scaleData (s : Data m K) (c : Cl K) : Data m K :=
  fun v i => quarticClassLocalDiagonal c v * s v i

theorem Frame.scale (hs : Frame A s) (c : Cl K) : Frame (dilate A c) (scaleData s c) := by
  constructor
  · intro v i
    rw [scaleData,Units.val_mul,map_mul,quarticClassLocalDiagonal_value,hs.value,← WithZero.exp_add,
      dilate,Units.val_mul,FractionalIdeal.count_mul K v (rep c).ne_zero (A i).ne_zero,
      neg_add,rep,FractionalIdeal.coe_mk0]
    rfl
  · filter_upwards [hs.finite,quarticClassLocalDiagonal_cofinite c] with v hv hc
    funext i
    simp [scaleData,hv,hc.1]

theorem relative_scale (s t : Data m K) (c d : Cl K) (g : GL (Fin m) K) (v : FinitePrime K) :
    (relative (scaleData s c) (scaleData t d) g v).val =
      ((quarticClassLocalDiagonal d v).val / (quarticClassLocalDiagonal c v).val) •
        (relative s t g v).val := by
  apply Matrix.ext
  intro i j
  simp only [relative_apply,scaleData,Units.val_mul,Matrix.smul_apply,smul_eq_mul,
    div_eq_mul_inv,mul_inv]
  ring

omit [NumberField K] in
theorem scalar_mul_apply (a : Kˣ) (g : GL (Fin m) K) (i j : Fin m) :
    (GeneralLinearGroup.scalar (Fin m) a * g).val i j = (a:K) * g.val i j := by
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Matrix.diagonal_mul]

theorem relative_scalar (s t : Data m K) (g : GL (Fin m) K) (a : Kˣ) (v : FinitePrime K) :
    (relative s t (GeneralLinearGroup.scalar (Fin m) a * g) v).val =
      algebraMap K (LocalField v) (a:K) • (relative s t g v).val := by
  apply Matrix.ext
  intro i j
  rw [relative_apply,scalar_mul_apply,map_mul,Matrix.smul_apply,smul_eq_mul,relative_apply]
  ring

def Projective (s t : Data m K) (γ : GL (Fin m) K) :=
  ∀ v, localProjectiveMatrixRel v 1 (relative s t γ v).val

theorem project_of_arrow (hs : Frame A s) (ht : Frame B t) {c d : Cl K}
    (h : Arrow (dilate A c) (dilate B d) γ) : Projective s t γ := by
  intro v
  have hg := (arrow_iff_relative (hs.scale c) (ht.scale d)).mp h v
  rw [relative_scale] at hg
  let z := (quarticClassLocalDiagonal d v).val / (quarticClassLocalDiagonal c v).val
  have hz : z ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  refine ⟨z⁻¹,inv_ne_zero hz,_,hg,?_⟩
  rw [Matrix.one_mul,smul_smul,inv_mul_cancel₀ hz,one_smul]

theorem project_of_plain_arrow (hs : Frame A s) (ht : Frame B t)
    (h : Arrow A B γ) : Projective s t γ := by
  intro v
  exact ⟨1,one_ne_zero,_,(arrow_iff_relative hs ht).mp h v,by simp⟩

private theorem project_scalars (hs : Frame A s) (ht : Frame B t) (h : Projective s t γ) :
    ∃ z : ∀ v : FinitePrime K, (LocalField v)ˣ, (∀ᶠ v in cofinite, z v = 1) ∧
      ∀ v, localGL v ((z v).val⁻¹ • (relative s t γ v).val) := by
  have hx (v : FinitePrime K) : ∃ z : (LocalField v)ˣ,
      (localGL v (relative s t γ v).val → z = 1) ∧
      localGL v (z.val⁻¹ • (relative s t γ v).val) := by
    by_cases hg : localGL v (relative s t γ v).val
    · exact ⟨1,fun _ => rfl,by simpa using hg⟩
    obtain ⟨z,hz,w,hw,he⟩ := h v
    refine ⟨Units.mk0 z hz,fun h' => (hg h').elim,?_⟩
    rw [Units.val_mk0,he,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hz,one_smul]
    exact hw
  choose z hz using hx
  exact ⟨z,(relative_cofinite hs ht γ).mono fun v hv => (hz v).1 hv,fun v => (hz v).2⟩


/-- Lift the projective relation after fixing the target scalar class.
The source class absorbs all remaining finite valuations. -/
theorem project_lift (hs : Frame A s) (ht : Frame B t) (h : Projective s t γ) (c : Cl K) :
    ∃ (d : Cl K) (a : Kˣ), Arrow (dilate A c) (dilate B d)
      (GeneralLinearGroup.scalar (Fin m) a * γ) := by
  obtain ⟨z,hz,hg⟩ := project_scalars hs ht h
  let w (v : FinitePrime K) := quarticClassLocalDiagonal c v / z v
  have hw : ∀ᶠ v in cofinite, w v = 1 := by
    filter_upwards [hz,quarticClassLocalDiagonal_cofinite c] with v h₁ h₂
    unfold w
    rw [h₁,h₂.1,div_one]
  obtain ⟨a,ha⟩ := quarticAdelicIdeal_factor w hw
  let d := quarticAdelicIdealClass w
  refine ⟨d,a,(arrow_iff_relative (hs.scale c) (ht.scale d)).mpr ?_⟩
  intro v
  let u := algebraMap K (LocalField v) (a:K) * (quarticClassLocalDiagonal d v).val / (w v).val
  have hu : localValuation v u = 1 := by
    unfold u
    rw [map_div₀,map_mul,← ha v,div_self]
    exact (localValuation v).ne_zero_iff.mpr (w v).ne_zero
  have h' := localGL_smul_unit v (hg v) u hu
  rw [relative_scale,relative_scalar,smul_smul]
  rw [smul_smul] at h'
  have he : (quarticClassLocalDiagonal d v).val / (quarticClassLocalDiagonal c v).val *
      algebraMap K (LocalField v) (a:K) = u * (z v).val⁻¹ := by
    unfold u w
    rw [Units.val_div_eq_div_val]
    field_simp
  rw [he]
  exact h'

end SelmerRank.CubicWeilFinite
