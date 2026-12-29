import SelmerRank.QuarticLocalMatrix
import SelmerRank.LocalDensitySeries

set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

def localMatrix2Residue (k : ℕ) (g : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) :
    Matrix (Fin 2) (Fin 2) (LocalIntegers v ⧸ localResidueIdeal v k) :=
  fun i j => Ideal.Quotient.mk _ ⟨g i j,hg.1 i j⟩

theorem localMatrix2Residue_eq (k : ℕ) (g h : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hg : localGL2 v g) (hh : localGL2 v h)
    (he : localMatrix2Residue v k g hg = localMatrix2Residue v k h hh) :
    ∀ i j, localValuation v (h i j-g i j) ≤ residueThreshold k := by
  intro i j
  have he' := congrFun (congrFun he i) j
  change Ideal.Quotient.mk (localResidueIdeal v k) (⟨g i j,hg.1 i j⟩ : LocalIntegers v) =
    Ideal.Quotient.mk _ (⟨h i j,hh.1 i j⟩ : LocalIntegers v) at he'
  have hmem := (Ideal.Quotient.eq.mp he'.symm)
  exact hmem

theorem localMatrix2_mul_near (k : ℕ) (g E : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hg : localGL2 v g) (hE : ∀ i j, localValuation v (E i j) ≤ residueThreshold k) :
    ∀ i j, localValuation v ((g*E) i j) ≤ residueThreshold k := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((localValuation v).map_add _ _).trans (max_le
    (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hg.1 i 0)).trans (hE 0 j))
    (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hg.1 i 1)).trans (hE 1 j)))

theorem localMatrix2Residue_conjugate (k : ℕ)
    (g h : Matrix (Fin 2) (Fin 2) (LocalField v)) (hg : localGL2 v g) (hh : localGL2 v h)
    (he : localMatrix2Residue v k g hg = localMatrix2Residue v k h hh) :
    ∃ w : Matrix (Fin 2) (Fin 2) (LocalField v), localGL2 v w ∧
      h * !![localUniformizerPow v k,0;0,1] = g * !![localUniformizerPow v k,0;0,1] * w := by
  let B := g⁻¹*h
  have hB : localGL2 v B := localGL2_mul v (localGL2_inv v hg) hh
  have hn := localMatrix2_mul_near v k g⁻¹ (h-g) (localGL2_inv v hg)
    (localMatrix2Residue_eq v k g h hg hh he)
  have hnear : g⁻¹*(h-g) = B-1 := by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr (localGL2_det_ne_zero v hg))]
  rw [hnear] at hn
  have hb01 : localValuation v (B 0 1) ≤ residueThreshold k := by
    simpa using hn 0 1
  let t := localUniformizerPow v k
  have ht : t ≠ 0 := localUniformizerPow_nonzero v k
  have htv : localValuation v t = residueThreshold k := localUniformizerPow_value v k
  let w : Matrix (Fin 2) (Fin 2) (LocalField v) := !![B 0 0,B 0 1/t;t*B 1 0,B 1 1]
  have hw : localGL2 v w := by
    refine ⟨?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact hB.1 0 0
      · change localValuation v (B 0 1/t) ≤ 1
        rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr ht),htv]
        exact hb01
      · change localValuation v (t*B 1 0) ≤ 1
        rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (hB.1 1 0)).trans (by rw [htv]; simp [residueThreshold])
      · exact hB.1 1 1
    · have hdet : w.det = B.det := by
        rw [Matrix.det_fin_two,Matrix.det_fin_two]
        change B 0 0*B 1 1-(B 0 1/t)*(t*B 1 0) = _
        field_simp [ht]
      rw [hdet,hB.2]
  refine ⟨w,hw,?_⟩
  have hD : B * !![t,0;0,1] = !![t,0;0,1]*w := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [w]
    · ring
    · rw [← mul_div_assoc,mul_div_cancel_left₀ _ ht]
    · ring
  have heg : g*B = h := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr (localGL2_det_ne_zero v hg)),Matrix.one_mul]
  change h*!![t,0;0,1] = _
  rw [← heg,Matrix.mul_assoc,hD,← Matrix.mul_assoc]

/-- Equivalence by a nonzero scalar and a right integral determinant-unit matrix.
For the right-action convention this is the local quotient used to bound
the integral orbit representatives. -/
def localProjectiveRightRel (g h : Matrix (Fin 2) (Fin 2) (LocalField v)) : Prop :=
  ∃ z : LocalField v, z ≠ 0 ∧ ∃ w, localGL2 v w ∧ h = z • (g*w)

theorem localProjectiveRightRel_refl (g : Matrix (Fin 2) (Fin 2) (LocalField v)) :
    localProjectiveRightRel v g g :=
  ⟨1,one_ne_zero,1,localGL2_one v,by simp⟩

theorem localProjectiveRightRel_symm {g h : Matrix (Fin 2) (Fin 2) (LocalField v)}
    (he : localProjectiveRightRel v g h) : localProjectiveRightRel v h g := by
  obtain ⟨z,hz,w,hw,rfl⟩ := he
  refine ⟨z⁻¹,inv_ne_zero hz,w⁻¹,localGL2_inv v hw,?_⟩
  rw [Matrix.smul_mul,smul_smul,inv_mul_cancel₀ hz,one_smul,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv w (isUnit_iff_ne_zero.mpr (localGL2_det_ne_zero v hw)),Matrix.mul_one]

theorem localProjectiveRightRel_trans {g h j : Matrix (Fin 2) (Fin 2) (LocalField v)}
    (he : localProjectiveRightRel v g h) (he' : localProjectiveRightRel v h j) :
    localProjectiveRightRel v g j := by
  obtain ⟨z,hz,w,hw,rfl⟩ := he
  obtain ⟨t,ht,u,hu,rfl⟩ := he'
  refine ⟨t*z,mul_ne_zero ht hz,w*u,localGL2_mul v hw hu,?_⟩
  rw [Matrix.smul_mul,smul_smul,Matrix.mul_assoc]

def localProjectiveRightSetoid : Setoid (Matrix (Fin 2) (Fin 2) (LocalField v)) where
  r := localProjectiveRightRel v
  iseqv := ⟨localProjectiveRightRel_refl v,localProjectiveRightRel_symm v,localProjectiveRightRel_trans v⟩

abbrev LocalQuarticCoset (v : FinitePrime K) := Quotient (localProjectiveRightSetoid v)

def admissibleQuarticCosets (f : BinaryQuartic (LocalField v)) : Set (LocalQuarticCoset v) :=
  {q | ∃ g : Matrix (Fin 2) (Fin 2) (LocalField v), g.det ≠ 0 ∧ (f.transform g).IsLocalIntegral v ∧
    Quotient.mk (localProjectiveRightSetoid v) g = q}

abbrev LocalQuarticCode (v : FinitePrime K) (ν : ℕ) :=
  Σ k : Fin (ν+1), Matrix (Fin 2) (Fin 2) (LocalIntegers v ⧸ localResidueIdeal v k.val)

theorem admissibleQuarticCosets_has_code (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant ≠ 0) (q : admissibleQuarticCosets v f) :
    ∃ (k : Fin (localNatOrder v (f.integralLift v hf).discInvariant+1))
      (u : Matrix (Fin 2) (Fin 2) (LocalField v)) (_hu : localGL2 v u),
      Quotient.mk (localProjectiveRightSetoid v) (u * !![localUniformizerPow v k.val,0;0,1]) = q.val := by
  obtain ⟨g,hg,hfg,he⟩ := q.property
  obtain ⟨z,k,hz,hk,u,w,hu,hw,hgw⟩ := quartic_cartan_denominator_bound v f hf hd g hg hfg
  refine ⟨⟨k,by omega⟩,u,hu,?_⟩
  rw [← he]
  apply Quotient.sound
  exact ⟨z,hz,w,hw,hgw⟩

theorem admissibleQuarticCosets_count (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant ≠ 0) :
    let ν := localNatOrder v (f.integralLift v hf).discInvariant
    Finite (admissibleQuarticCosets v f) ∧
      Nat.card (admissibleQuarticCosets v f) ≤ ∑ k : Fin (ν+1), (v.asIdeal.absNorm^k.val)^4 := by
  let ν := localNatOrder v (f.integralLift v hf).discInvariant
  let repr := fun q : admissibleQuarticCosets v f => admissibleQuarticCosets_has_code v f hf hd q
  let k := fun q => (repr q).choose
  let u := fun q => (repr q).choose_spec.choose
  let hu := fun q => (repr q).choose_spec.choose_spec.choose
  let he := fun q => (repr q).choose_spec.choose_spec.choose_spec
  let code : admissibleQuarticCosets v f → LocalQuarticCode v ν := fun q =>
    ⟨k q,localMatrix2Residue v (k q).val (u q) (hu q)⟩
  have hi : Function.Injective code := by
    intro q q' hh
    have hk : k q = k q' := congrArg Sigma.fst hh
    have hres : localMatrix2Residue v (k q).val (u q) (hu q) =
        localMatrix2Residue v (k q).val (u q') (hu q') := by
      have hs := Sigma.mk.inj_iff.mp hh |>.2
      change HEq (localMatrix2Residue v (k q).val (u q) (hu q))
        (localMatrix2Residue v (k q').val (u q') (hu q')) at hs
      exact eq_of_heq (hs.trans (by rw [← hk]))
    obtain ⟨w,hw,hw'⟩ := localMatrix2Residue_conjugate v (k q).val (u q) (u q') (hu q) (hu q') hres
    apply Subtype.ext
    rw [← he q,← he q']
    change Quotient.mk (localProjectiveRightSetoid v) (u q * !![localUniformizerPow v (k q).val,0;0,1]) =
      Quotient.mk (localProjectiveRightSetoid v) (u q' * !![localUniformizerPow v (k q').val,0;0,1])
    rw [← hk]
    apply Quotient.sound
    exact ⟨1,one_ne_zero,w,hw,by simpa using hw'⟩
  let (k : Fin (ν+1)) := localResidueQuotient_finite v k.val
  let : Finite (admissibleQuarticCosets v f) := Finite.of_injective code hi
  refine ⟨inferInstance,(Nat.card_le_card_of_injective code hi).trans_eq ?_⟩
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  change Nat.card (Fin 2 → Fin 2 → (LocalIntegers v ⧸ localResidueIdeal v k.val)) = _
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,localResidueQuotient_card,← pow_mul]


theorem admissibleQuarticCosets_power_bound (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant ≠ 0) :
    let ν := localNatOrder v (f.integralLift v hf).discInvariant
    Finite (admissibleQuarticCosets v f) ∧
      Nat.card (admissibleQuarticCosets v f) ≤ v.asIdeal.absNorm^(5*ν) := by
  let ν := localNatOrder v (f.integralLift v hf).discInvariant
  obtain ⟨hfin,hcard⟩ := admissibleQuarticCosets_count v f hf hd
  let q := v.asIdeal.absNorm
  have hq : 2 ≤ q := by
    have hh : (2:ℝ) ≤ (q:ℝ) := primeNorm_two_le v
    exact_mod_cast hh
  have hn : ∀ n : ℕ, n+1 ≤ q^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (show n+1+1 ≤ (n+1)*q by nlinarith).trans (Nat.mul_le_mul_right q ih)
  refine ⟨hfin,hcard.trans ?_⟩
  calc
    _ ≤ ∑ _ : Fin (ν+1), (q^ν)^4 := by
      apply Finset.sum_le_sum
      intro k _
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by have hk := k.isLt; change k.val ≤ localNatOrder v (f.integralLift v hf).discInvariant; omega)) _
    _ = (ν+1)*(q^ν)^4 := by simp
    _ ≤ q^ν*(q^ν)^4 := Nat.mul_le_mul_right _ (hn ν)
    _ = _ := by rw [← pow_succ',← pow_mul,show ν*5=5*ν by ring]

theorem admissibleQuarticCosets_good_card (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant ≠ 0) (hν : localNatOrder v (f.integralLift v hf).discInvariant = 0) :
    Nat.card (admissibleQuarticCosets v f) = 1 := by
  obtain ⟨hfin,hcard⟩ := admissibleQuarticCosets_power_bound v f hf hd
  let : Finite (admissibleQuarticCosets v f) := hfin
  let : Nonempty (admissibleQuarticCosets v f) := ⟨⟨Quotient.mk (localProjectiveRightSetoid v) 1,
    ⟨1,by simp,by
      let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
      rw [BinaryQuartic.transform_one]; exact hf,rfl⟩⟩⟩
  rw [hν,mul_zero,pow_zero] at hcard
  exact le_antisymm hcard (Nat.card_pos)

end SelmerRank
