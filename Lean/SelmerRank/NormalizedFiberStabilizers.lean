import SelmerRank.NormalizedFiberSystem

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
noncomputable section
open Matrix MvPolynomial TrivSqZeroExt
open scoped Classical BigOperators

namespace SelmerRank
variable {n r c : ℕ} {k : Type} [Field k]

namespace NormalizedFiber

variable {m l d : ℕ} {R : Type} [CommRing R]

def cubic : Action 3 1 10 where
  act := fun g _ => cubicActionMatrix g
  natural := fun φ g _ => cubicActionMatrix_map φ g

def quadric : Action 2 4 20 where
  act := quadricActionMatrix
  natural := quadricActionMatrix_map

def pfaffian : Action 5 5 50 where
  act := pfaffianActionMatrix
  natural := pfaffianActionMatrix_map

theorem cubic_right : RightCompatible cubic k :=
  cubic.right_of_field (fun _ _ _ g g' _ _ => cubicActionMatrix_mul g g')

theorem quadric_right : RightCompatible quadric k :=
  quadric.right_of_field (fun _ _ _ g g' h h' => quadricActionMatrix_mul_field g g' h h')

theorem pfaffian_right : RightCompatible pfaffian k :=
  pfaffian.right_of_field (fun F _ _ g g' h h' =>
    pfaffianActionMatrix_mul_field (by norm_num : (2:F)≠0) g g' h h')

theorem cubic_directions (b : Fin 10→k) : HasDirections cubic b (cubicTangentMatrix b) := by
  intro j
  have he := cubicSLChart_dual_eval b j
  rw [cubicSLChart_action_matrix] at he
  refine ⟨_,(1 : Mat 1 (TrivSqZeroExt k k)),dual_sl_fst cubicChartIndex j,?_,
    slChart_det _ _,det_one,?_⟩
  · rw [←dualMatrix_one,dualMatrix_fst]
  · intro i
    exact congrArg TrivSqZeroExt.snd (congrFun he i)

theorem quadric_directions (b : Fin 20→k) : HasDirections quadric b (quadricTangentMatrix b) := by
  intro j
  have he := quadricSLChart_dual_eval b j
  rw [quadricSLChart_action_matrix] at he
  refine ⟨_,_,dual_sl_fst (fun z=>quadricChartIndex (Sum.inl z)) j,
      dual_sl_fst (fun z=>quadricChartIndex (Sum.inr z)) j,slChart_det _ _,slChart_det _ _,?_⟩
  intro i
  exact congrArg TrivSqZeroExt.snd (congrFun he i)

theorem pfaffian_directions (b : Fin 50→k) : HasDirections pfaffian b (pfaffianTangentMatrix b) := by
  intro j
  have he := pfaffianSLChart_dual_eval b j
  rw [pfaffianSLChart_action_matrix] at he
  refine ⟨_,_,dual_sl_fst (fun z=>pfaffianChartIndex (Sum.inl z)) j,
      dual_sl_fst (fun z=>pfaffianChartIndex (Sum.inr z)) j,slChart_det _ _,slChart_det _ _,?_⟩
  intro i
  exact congrArg TrivSqZeroExt.snd (congrFun he i)

theorem paired_stabilizer_list (A : Action m l d) (u : Entry m l ≃ Fin n)
    (e : Fin r ⊕ Fin 2 ≃ Fin n) (i₀ : Fin m) (j₀ : Fin l) (q : ℕ)
    (hq : 0<q) (hbal : 2*m=l*q)
    (hf : ∀ (F : Type) [Field F] [CharZero F] (g g' : Mat m F) (h h' : Mat l F),
      A.act g' h' * A.act g h = A.act (g*g') (h*h'))
    (hc : ∀ (F : Type) [Field F] (g : Mat m F) (h : Mat l F) (a : Fin d→F)
      (t : F), t≠0 → A.act (t⁻¹^2 • g) (t • h) *ᵥ a = A.act g h *ᵥ a) :
    ∃ M : ℕ, ∀ {k : Type} [Field k] (a b : Fin d→k) (G : Mat m k) (H : Mat l k),
      G.det*H.det^q=1 → A.act G H *ᵥ a=b →
      ∀ (T : Matrix (Fin d) (Fin r) k) (J : Fin r→Fin d), (T.submatrix J id).det ≠ 0 →
      HasDirections A (fun i => algebraMap k (AlgebraicClosure k) (b i))
        (T.map (algebraMap k (AlgebraicClosure k))) →
      ∃ L : Finset (Mat m k × Mat l k), L.card ≤ M ∧
        ∀ (s : Mat m k) (t : Mat l k), s.det*t.det^q=1 → A.act s t *ᵥ a=a →
          ∃ p ∈ L, ∃ z w : k, z≠0 ∧ w≠0 ∧ s=z • p.1 ∧ t=w • p.2 := by
  obtain ⟨M,hM⟩ := projective_bound A u e i₀ j₀
  refine ⟨M,?_⟩
  intro k _ a b G H he hA T J hT hd
  let E := AlgebraicClosure k
  let φ := algebraMap k E
  let S := {p : Mat m k × Mat l k // p.1.det*p.2.det^q=1 ∧ A.act p.1 p.2 *ᵥ a=a}
  let g (s : S) := s.val.1*G
  let h (s : S) := s.val.2*H
  have nz (x y : k) (hxy : x*y^q=1) : x≠0 ∧ y≠0 := by
    constructor
    · intro h; rw [h,zero_mul] at hxy; exact zero_ne_one hxy
    · intro h; rw [h,zero_pow hq.ne',mul_zero] at hxy; exact zero_ne_one hxy
  have hχ (s : S) : (g s).det*(h s).det^q=1 := by
    dsimp only [g,h]
    rw [det_mul,det_mul,mul_pow,mul_mul_mul_comm,s.property.1,he,one_mul]
  have heq (s : S) : A.act (g s) (h s) *ᵥ a=b := by
    dsimp only [g,h]
    rw [←A.mul_of_field hf,←mulVec_mulVec,s.property.2,hA]
  have hnorm (s : S) : ∃ z w : E,z≠0 ∧ w≠0 ∧
      (z • (g s).map φ).det=1 ∧ (w • (h s).map φ).det=1 ∧
      A.act (z • (g s).map φ) (w • (h s).map φ) *ᵥ (φ ∘ a)=φ ∘ b := by
    have hg' : ((g s).map φ).det*((h s).map φ).det^q=1 := by
      change (φ.mapMatrix (g s)).det*(φ.mapMatrix (h s)).det^q=1
      rw [←φ.map_det,←φ.map_det,←map_pow,←map_mul,hχ,map_one]
    have hh' : ((h s).map φ).det≠0 := by
      change (φ.mapMatrix (h s)).det≠0
      rw [←φ.map_det]
      exact (map_ne_zero φ).mpr (nz _ _ (hχ s)).2
    obtain ⟨t,ht,hg,hh⟩ := paired_det_normalize hbal (lt_of_le_of_lt (Nat.zero_le _) j₀.isLt) _ _ hg' hh'
    refine ⟨t⁻¹^2,t,pow_ne_zero _ (inv_ne_zero ht),ht,hg,hh,?_⟩
    rw [hc _ _ _ _ _ ht,←A.natural,←heq s]
    funext i
    exact (φ.map_mulVec _ _ _).symm
  obtain ⟨L,hL,hf'⟩ := hM φ (A.right_of_field hf) (φ ∘ a) (φ ∘ b) (T.map φ) J
    (minor_lift φ T J hT) hd g h hnorm
  refine ⟨L.image Subtype.val,Finset.card_image_le.trans hL,?_⟩
  intro s t hst hfix
  obtain ⟨p,hp,z,w,hz,hw,hg,hh⟩ := hf' ⟨(s,t),hst,hfix⟩
  exact ⟨p.val,Finset.mem_image.mpr ⟨p,hp,rfl⟩,z,w,hz,hw,
    right_cancel_smul _ _ _ _ (nz _ _ he).1 hg,right_cancel_smul _ _ _ _ (nz _ _ he).2 hh⟩

theorem cubic_stabilizer_list :
    ∃ M : ℕ, ∀ {k : Type} [Field k] (f : TernaryCubic k) (b : Fin 10→k) (G : Mat 3 k),
      G.det≠0 → f.transform G=TernaryCubic.ofCoordinates b →
      ∀ J : Fin 8→Fin 10,((cubicTangentMatrix b).submatrix J id).det≠0 →
      ∃ L : Finset (Mat 3 k), L.card≤M ∧ ∀ s : Mat 3 k, s.det≠0 → f.transform s=f →
        ∃ t ∈ L, ∃ z : k, z≠0 ∧ s=z • t := by
  let u : Entry 3 1 ≃ Fin 10 := Fintype.equivFinOfCardEq (by decide)
  obtain ⟨M,hM⟩ := projective_bound cubic u cubicAugmentIndex 0 0
  refine ⟨M,?_⟩
  intro k _ f b G hG he J hT
  let E := AlgebraicClosure k
  let φ := algebraMap k E
  let S := {s : Mat 3 k // s.det≠0 ∧ f.transform s=f}
  let g (s : S) := s.val*G
  let h (_ : S) := (1:Mat 1 k)
  have hd : HasDirections cubic (φ ∘ b) ((cubicTangentMatrix b).map φ) := by
    rw [cubicTangentMatrix_map]
    exact cubic_directions _
  have hnorm (s : S) : ∃ z w : E,z≠0 ∧ w≠0 ∧
      (z • (g s).map φ).det=1 ∧ (w • (h s).map φ).det=1 ∧
      cubic.act (z • (g s).map φ) (w • (h s).map φ) *ᵥ (φ ∘ f.coordinates)=φ ∘ b := by
    have hg : (g s).det≠0 := by
      dsimp only [g]
      rw [Matrix.det_mul]
      exact mul_ne_zero s.property.1 hG
    have hgb : f.transform (g s)=TernaryCubic.ofCoordinates b := by
      dsimp only [g]
      rw [←TernaryCubic.transform_mul,s.property.2,he]
    have hg' : ((g s).map φ).det=φ (g s).det := (φ.map_det _).symm
    have hn := (map_ne_zero φ).mpr hg
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (φ (g s).det)⁻¹ (by decide : 0<3)
    have ht0 : t≠0 := by
      intro hz; rw [hz,zero_pow (by decide)] at ht; exact inv_ne_zero hn ht.symm
    have hdt : (t • (g s).map φ).det=1 := by
      rw [Matrix.det_smul,Fintype.card_fin,ht,hg',inv_mul_cancel₀ hn]
    refine ⟨t,1,ht0,one_ne_zero,hdt,?_,?_⟩
    · rw [one_smul]
      change (φ.mapMatrix (1:Mat 1 k)).det=1
      rw [←φ.map_det,Matrix.det_one,map_one]
    change cubicActionMatrix (t • (g s).map φ) *ᵥ (φ ∘ f.coordinates)=φ ∘ b
    rw [cubicActionMatrix_det_one_transform _ _ hdt,
      show t • (g s).map φ=(g s).map φ * (t • 1) by rw [Matrix.mul_smul,Matrix.mul_one],
      ←TernaryCubic.transform_mul,TernaryCubic.transform_scalar _ _ ht0]
    funext i
    change (C ((g s).map φ).det⁻¹*
      matrixSubstitution ((g s).map φ) (ternaryCubicOfCoeffs (φ ∘ f.coordinates))).coeff
      (cubicCoefficientMonomial i)=φ (b i)
    rw [coeff_C_mul,hg']
    have hc := congrFun (congrArg TernaryCubic.coordinates hgb) i
    rw [TernaryCubic.coordinates_ofCoordinates] at hc
    have heq : (f.transform (g s)).coordinates i=
        (g s).det⁻¹*(cubicActionMatrix (g s) *ᵥ f.coordinates) i := by
      rw [cubicActionMatrix_mulVec]
      change (C (g s).det⁻¹ * matrixSubstitution (g s) f.val).coeff _=_
      rw [coeff_C_mul]
      have he' : ternaryCubicOfCoeffs f.coordinates=f.val :=
        congrArg Subtype.val (TernaryCubic.ofCoordinates_coordinates f)
      rw [he']
      rfl
    rw [←hc,heq,map_mul,map_inv₀,φ.map_mulVec,cubicActionMatrix_map,cubicActionMatrix_mulVec]
    rfl
  obtain ⟨L,hL,hf⟩ := hM φ cubic_right (φ ∘ f.coordinates) (φ ∘ b) ((cubicTangentMatrix b).map φ)
    J (minor_lift φ _ _ hT) hd g h hnorm
  refine ⟨L.image Subtype.val,Finset.card_image_le.trans hL,?_⟩
  intro s hs hfix
  obtain ⟨t,ht,z,_,hz,_,hg,_⟩ := hf ⟨s,hs,hfix⟩
  exact ⟨t.val,Finset.mem_image.mpr ⟨t,ht,rfl⟩,z,hz,right_cancel_smul _ _ _ _ hG hg⟩

theorem quadric_stabilizer_list :
    ∃ M : ℕ, ∀ {k : Type} [Field k] (a b : Fin 20→k) (G : Mat 2 k) (H : Mat 4 k),
      G.det*H.det=1 → quadricVectorTransform a G H=b →
      ∀ J : Fin 18→Fin 20,((quadricTangentMatrix b).submatrix J id).det ≠ 0 →
      ∃ L : Finset (Mat 2 k × Mat 4 k), L.card ≤ M ∧
        ∀ (s : Mat 2 k) (t : Mat 4 k), s.det*t.det=1 → quadricVectorTransform a s t=a →
          ∃ p ∈ L, ∃ z w : k, z≠0 ∧ w≠0 ∧ s=z • p.1 ∧ t=w • p.2 := by
  let u : Entry 2 4 ≃ Fin 20 := Fintype.equivFinOfCardEq (by decide)
  have hf : ∀ (F : Type) [Field F] [CharZero F] (g g' : Mat 2 F) (h h' : Mat 4 F),
      quadric.act g' h' * quadric.act g h = quadric.act (g*g') (h*h') :=
    fun F _ _ g g' h h' => quadricActionMatrix_mul_field g g' h h'
  have hc : ∀ (F : Type) [Field F] (g : Mat 2 F) (h : Mat 4 F) (a : Fin 20→F)
      (t : F), t≠0 → quadric.act (t⁻¹^2 • g) (t • h) *ᵥ a = quadric.act g h *ᵥ a := by
    intro F _ g h a t ht
    change quadricActionMatrix _ _ *ᵥ a=quadricActionMatrix _ _ *ᵥ a
    rw [quadricActionMatrix_field,quadricActionMatrix_field,quadricVectorTransform_central _ _ _ _ ht]
  obtain ⟨M,hM⟩ := paired_stabilizer_list quadric u quadricAugmentIndex 0 0 1 (by decide) (by decide) hf hc
  refine ⟨M,?_⟩
  intro k _ a b G H he hA J hT
  have hd : HasDirections quadric (fun i=>algebraMap k (AlgebraicClosure k) (b i))
      ((quadricTangentMatrix b).map (algebraMap k (AlgebraicClosure k))) := by
    rw [quadricTangentMatrix_map]
    exact quadric_directions _
  have hA' : quadric.act G H *ᵥ a=b := (quadricActionMatrix_field a G H).trans hA
  obtain ⟨L,hL,hf'⟩ := hM a b G H (by rwa [pow_one]) hA' _ J hT hd
  refine ⟨L,hL,?_⟩
  intro s t hst hfix
  exact hf' s t (by rwa [pow_one]) ((quadricActionMatrix_field a s t).trans hfix)

theorem pfaffian_stabilizer_list :
    ∃ M : ℕ, ∀ {k : Type} [Field k] (a b : Fin 50→k) (G : Mat 5 k) (H : Mat 5 k),
      G.det*H.det^2=1 → pfaffianVectorTransform a G H=b →
      ∀ J : Fin 48→Fin 50,((pfaffianTangentMatrix b).submatrix J id).det ≠ 0 →
      ∃ L : Finset (Mat 5 k × Mat 5 k), L.card ≤ M ∧
        ∀ (s : Mat 5 k) (t : Mat 5 k), s.det*t.det^2=1 → pfaffianVectorTransform a s t=a →
          ∃ p ∈ L, ∃ z w : k, z≠0 ∧ w≠0 ∧ s=z • p.1 ∧ t=w • p.2 := by
  let u : Entry 5 5 ≃ Fin 50 := Fintype.equivFinOfCardEq (by decide)
  have hf : ∀ (F : Type) [Field F] [CharZero F] (g g' : Mat 5 F) (h h' : Mat 5 F),
      pfaffian.act g' h' * pfaffian.act g h = pfaffian.act (g*g') (h*h') :=
    fun F _ _ g g' h h' => pfaffianActionMatrix_mul_field (by norm_num : (2:F)≠0) g g' h h'
  have hc : ∀ (F : Type) [Field F] (g : Mat 5 F) (h : Mat 5 F) (a : Fin 50→F)
      (t : F), t≠0 → pfaffian.act (t⁻¹^2 • g) (t • h) *ᵥ a = pfaffian.act g h *ᵥ a := by
    intro F _ g h a t ht
    change pfaffianActionMatrix _ _ *ᵥ a=pfaffianActionMatrix _ _ *ᵥ a
    rw [pfaffianActionMatrix_field,pfaffianActionMatrix_field,pfaffianVectorTransform_central _ _ _ _ ht]
  obtain ⟨M,hM⟩ := paired_stabilizer_list pfaffian u pfaffianAugmentIndex 0 0 2 (by decide) (by decide) hf hc
  refine ⟨M,?_⟩
  intro k _ a b G H he hA J hT
  have hd : HasDirections pfaffian (fun i=>algebraMap k (AlgebraicClosure k) (b i))
      ((pfaffianTangentMatrix b).map (algebraMap k (AlgebraicClosure k))) := by
    rw [pfaffianTangentMatrix_map]
    exact pfaffian_directions _
  have hA' : pfaffian.act G H *ᵥ a=b := (pfaffianActionMatrix_field a G H).trans hA
  obtain ⟨L,hL,hf'⟩ := hM a b G H he hA' _ J hT hd
  refine ⟨L,hL,?_⟩
  intro s t hst hfix
  exact hf' s t hst ((pfaffianActionMatrix_field a s t).trans hfix)

end NormalizedFiber
end SelmerRank
