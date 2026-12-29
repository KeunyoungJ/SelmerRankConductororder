import SelmerRank.QuarticLocalPlaceWeight
import SelmerRank.LocalPolynomialLift
import SelmerRank.LocalSquareNeighborhood

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix
open scoped Classical NumberField MatrixGroups

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

open MvPolynomial in
theorem regular_monic_linear_lift (a b c d : LocalIntegers v) (hd : d ∈ localResidueIdeal v 1) :
    ∃ z : LocalIntegers v, a*z^4 + b*z^3 + c*z^2 + z + d = 0 := by
  let p : Fin 1 → MvPolynomial (Fin 1) (LocalIntegers v) := fun _ =>
    C a * X 0 ^ 4 + C b * X 0 ^ 3 + C c * X 0 ^ 2 + X 0
  have he (i : Fin 1) : -d - eval 0 (p i) ∈ localResidueIdeal v 1 := by
    simpa [p] using (localResidueIdeal v 1).neg_mem hd
  obtain ⟨y,_,hy⟩ := regularPolynomial_local_lift v p 0 (fun _ => -d) he (by
    rw [Matrix.det_fin_one]
    simp [p])
  refine ⟨y 0,eq_neg_iff_add_eq_zero.mp ?_⟩
  simpa [p] using hy 0

theorem quartic_strong_local_zero (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (h : localValuation v f.a₄ < localValuation v (f.a₃^2)) : quarticLocalSoluble f := by
  have h3 : f.a₃^2 ≠ 0 := (localValuation v).pos_iff.mp (lt_of_le_of_lt zero_le h)
  have hq : localValuation v (f.a₄/f.a₃^2) < 1 := by
    rw [map_div₀,div_lt_iff₀ ((localValuation v).pos_iff.mpr h3),one_mul]
    exact h
  let q : LocalIntegers v := ⟨f.a₄/f.a₃^2,hq.le⟩
  have hq' : q ∈ localResidueIdeal v 1 := by
    rw [localResidueIdeal_iff]
    by_cases h : q = 0
    · exact Or.inl h
    right
    have hqlt : localValuation v (q:LocalField v) < 1 := hq
    rw [localNatOrder_val v q h,residueThreshold,←WithZero.exp_zero,WithZero.exp_lt_exp] at hqlt
    omega
  let F := f.integralLift v hf
  obtain ⟨z,hz⟩ := regular_monic_linear_lift v (F.a₀ * F.a₃^2) (F.a₁*F.a₃) F.a₂ q hq'
  have he := congrArg (LocalIntegers v).subtype hz
  simp only [map_add,map_mul,map_pow,map_zero] at he
  change f.a₀*f.a₃^2*(z:LocalField v)^4+f.a₁*f.a₃*(z:LocalField v)^3+f.a₂*(z:LocalField v)^2+
    (z:LocalField v)+f.a₄/f.a₃^2=0 at he
  have h₃ : f.a₃ ≠ 0 := fun h' => h3 (by rw [h']; simp)
  field_simp [h₃] at he
  refine ⟨f.a₃*z,1,0,Or.inr one_ne_zero,?_⟩
  unfold BinaryQuartic.eval
  linear_combination -he

theorem quartic_deep_last_soluble (f : BinaryQuartic (LocalField v)) (hf : f.IsLocalIntegral v)
    (hd : f.discInvariant ≠ 0) (n : ℕ) (hn : localNatOrder v (f.integralLift v hf).discInvariant<n)
    (h4 : localValuation v f.a₄ ≤ residueThreshold n) : quarticLocalSoluble f := by
  apply quartic_strong_local_zero v f hf
  refine h4.trans_lt (lt_of_not_ge ?_)
  intro h3
  let I := localResidueIdeal v n
  have hm : (f.integralLift v hf).discInvariant ∈ I := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,←BinaryQuartic.map_discInvariant]
    apply BinaryQuartic.discInvariant_zero_of_last_square
    · change (Ideal.Quotient.mk I (f.integralLift v hf).a₃)^2=0
      rw [←map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr h4
  rcases (localResidueIdeal_iff v _ _).mp hm with hz|hl
  · exact hd (by rw [← BinaryQuartic.integralLift_discInvariant v f hf,hz,ZeroMemClass.coe_zero])
  · exact hn.not_ge hl

theorem quartic_precise_last_soluble (f h : BinaryQuartic (LocalField v)) (hh : h.IsLocalIntegral v)
    (hd : h.discInvariant ≠ 0) (n j : ℕ)
    (hn : localNatOrder v (h.integralLift v hh).discInvariant < n)
    (hj : n + 2*localNatOrder v 2 ≤ j)
    (he : f.LocalCongruent v h j) (hs : ∃ w, w^2=f.a₄) : quarticLocalSoluble h := by
  have h4 : localValuation v (h.a₄-f.a₄) ≤ residueThreshold j :=
    BinaryQuartic.localCongruent_symm v he 4
  by_cases hdeep : localValuation v f.a₄ ≤ residueThreshold n
  · apply quartic_deep_last_soluble v h hh hd n hn
    have hc := ((localValuation v).map_add (h.a₄-f.a₄) f.a₄).trans (max_le
      (h4.trans (residueThreshold_antitone (by omega : n≤j))) hdeep)
    rwa [sub_add_cancel] at hc
  obtain ⟨w,hw⟩ := hs
  have h₄ : f.a₄ ≠ 0 := by
    intro h₀
    rw [h₀,map_zero] at hdeep
    exact hdeep zero_le
  have hval : residueThreshold (n-1) ≤ localValuation v f.a₄ := by
    have h₀ := (localValuation v).ne_zero_iff.mpr h₄
    rw [←WithZero.exp_log h₀,residueThreshold,WithZero.exp_le_exp]
    rw [←WithZero.exp_log h₀,residueThreshold,WithZero.exp_le_exp] at hdeep
    omega
  have hclose : localValuation v (h.a₄/f.a₄-1) ≤ residueThreshold (2*localNatOrder v 2+1) := by
    rw [show h.a₄/f.a₄-1 = (h.a₄-f.a₄)/f.a₄ by field_simp,map_div₀,
      div_le_iff₀ ((localValuation v).pos_iff.mpr h₄)]
    refine h4.trans (le_trans ?_ (mul_le_mul le_rfl hval zero_le zero_le))
    rw [residueThreshold_mul]
    exact residueThreshold_antitone (by omega)
  obtain ⟨r,hr⟩ := square_of_close_one v _ hclose
  exact ⟨0,1,w*r,Or.inr one_ne_zero,by
    rw [mul_pow,hw,hr,mul_div_cancel₀ _ h₄]; simp [BinaryQuartic.eval]⟩

theorem quarticLocalCongruent_integral_transform (f h : BinaryQuartic (LocalField v))
    (j : ℕ) (he : f.LocalCongruent v h j) (g : Matrix (Fin 2) (Fin 2) (LocalField v))
    (hg : localGL2 v g) : (f.transform g).LocalCongruent v (h.transform g) j := by
  have hd := quartic_scale_difference_integral v he
  have hi := BinaryQuartic.transform_localGL2_integral v _ hd g hg
  rw [BinaryQuartic.scaleCoeffs_transform,BinaryQuartic.difference_transform] at hi
  intro i
  have hc := (quarticIntegral_iff_coeffs v _).mp hi i
  rwa [BinaryQuartic.scaleCoeffs_coeffs,BinaryQuartic.difference_coeffs,map_mul,map_inv₀,
    localUniformizerPow_value,inv_mul_le_one₀ (zero_lt_iff.mpr WithZero.exp_ne_zero)] at hc

theorem quarticLocalSoluble_last_chart (f : BinaryQuartic (LocalField v)) (hs : quarticLocalSoluble f) :
    ∃ g : Matrix (Fin 2) (Fin 2) (LocalField v), localGL2 v g ∧ ∃ w, w^2=(f.transform g).a₄ := by
  obtain ⟨x,y,w,hxy,hw⟩ := hs
  rcases le_total (localValuation v x) (localValuation v y) with hl|hl
  · have hy : y ≠ 0 := by
      rcases hxy with h|h
      · exact (localValuation v).pos_iff.mp (((localValuation v).pos_iff.mpr h).trans_le hl)
      · exact h
    have ht : localValuation v (x/y) ≤ 1 := by
      rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr hy)]
      exact hl
    refine ⟨!![1,x/y;0,1], localGL2_upper v _ ht,w/y^2,?_⟩
    rw [← BinaryQuartic.translate_eq_transform,BinaryQuartic.translate_a4,BinaryQuartic.affinePolynomial_eval,
      div_pow,hw,show (y^2)^2=y^4 by ring,div_eq_mul_inv x,mul_comm x,div_eq_mul_inv,←inv_pow,
      mul_comm _ (y⁻¹^4)]
    have hu := f.eval_smul y⁻¹ x y
    rwa [inv_mul_cancel₀ hy,eq_comm] at hu
  · have hx : x ≠ 0 := by
      rcases hxy with h|h
      · exact h
      · exact (localValuation v).pos_iff.mp (((localValuation v).pos_iff.mpr h).trans_le hl)
    have ht : localValuation v (y/x) ≤ 1 := by
      rw [map_div₀,div_le_one₀ ((localValuation v).pos_iff.mpr hx)]
      exact hl
    refine ⟨!![0,1;1,0] * !![1,y/x;0,1], localGL2_mul v (localGL2_swap v) (localGL2_upper v _ ht),
      w/x^2,?_⟩
    let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
    rw [← BinaryQuartic.transform_mul,← BinaryQuartic.translate_eq_transform,BinaryQuartic.translate_a4,
      BinaryQuartic.affinePolynomial_eval,BinaryQuartic.transform_eval,div_pow,hw,show (x^2)^2=x^4 by ring]
    simp [Matrix.det_fin_two_of]
    rw [div_eq_mul_inv y,mul_comm y,div_eq_mul_inv,←inv_pow,mul_comm _ (x⁻¹^4)]
    have hu := f.eval_smul x⁻¹ x y
    rwa [inv_mul_cancel₀ hx,eq_comm] at hu

theorem quarticLocalSoluble_precision_one_way (f h : BinaryQuartic (LocalField v))
    (hh : h.IsLocalIntegral v) (hd : h.discInvariant ≠ 0) (j : ℕ)
    (hj : localNatOrder v (h.integralLift v hh).discInvariant + 1 + 2*localNatOrder v 2 ≤ j)
    (he : f.LocalCongruent v h j) (hs : quarticLocalSoluble f) : quarticLocalSoluble h := by
  obtain ⟨g,hg,hs'⟩ := quarticLocalSoluble_last_chart v _ hs
  have hg0 := localGL2_det_ne_zero v hg
  have hh' := h.transform_localGL2_integral v hh g hg
  have hd' : (h.transform g).discInvariant=h.discInvariant := by
    unfold BinaryQuartic.discInvariant
    rw [h.transform_I _ hg0,h.transform_J _ hg0]
  have hi : ((h.transform g).integralLift v hh').discInvariant=(h.integralLift v hh).discInvariant := by
    apply Subtype.ext
    rw [BinaryQuartic.integralLift_discInvariant,BinaryQuartic.integralLift_discInvariant,hd']
  let G := GeneralLinearGroup.mkOfDetNeZero g hg0
  apply quarticLocalSoluble_transform h G
  apply quartic_precise_last_soluble v _ _ hh' (hd'.trans_ne hd)
    (localNatOrder v (h.integralLift v hh).discInvariant + 1) j _ hj
    (quarticLocalCongruent_integral_transform v f h j he g hg) hs'
  rw [hi]
  omega

theorem quarticLocalSoluble_iff_of_congruent (f h : BinaryQuartic (LocalField v))
    (hf : f.IsLocalIntegral v) (hh : h.IsLocalIntegral v) (hd : f.discInvariant ≠ 0) (j : ℕ)
    (hj : localNatOrder v (f.integralLift v hf).discInvariant + 1 + 2*localNatOrder v 2 ≤ j)
    (he : f.LocalCongruent v h j) : quarticLocalSoluble f ↔ quarticLocalSoluble h := by
  have hdf : (f.integralLift v hf).discInvariant ≠ 0 := by
    intro hz
    exact hd (by rw [← BinaryQuartic.integralLift_discInvariant v f hf,hz,ZeroMemClass.coe_zero])
  obtain ⟨hdi,hν⟩ := localNatOrder_eq_of_congruent v hdf j (by omega)
    (quarticCongruent_discriminant v f h hf hh j he)
  have hdh : h.discInvariant≠0 := by
    rw [← BinaryQuartic.integralLift_discInvariant v h hh]
    exact fun hz=>hdi (Subtype.ext hz)
  exact ⟨quarticLocalSoluble_precision_one_way v f h hh hdh j (by rwa [hν]) he,
    quarticLocalSoluble_precision_one_way v h f hf hd j hj (BinaryQuartic.localCongruent_symm v he)⟩

end SelmerRank
