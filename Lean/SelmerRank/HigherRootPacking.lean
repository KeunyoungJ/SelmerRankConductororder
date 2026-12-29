import SelmerRank.HigherRootArch

/-! A rational root determines the remaining coefficient once the
leading and trailing coefficients and two middle coefficients are fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]

def RootBox (K : Type) [Field K] [NumberField K] (B : ℝ) :=
  {a : Fin 5 → 𝓞 K // (∀ i, a i ∈ integralArchBox B) ∧ (integerQuartic a).projectiveRoots.Nonempty}

theorem root_box_position (B : ℝ) (hB : 1 ≤ B) (a : RootBox K B)
    (ha : a.val 0 ≠ 0) (hb : a.val 4 ≠ 0) :
    ∃ x : RootPosition (a.val 0) (a.val 4) B, (integerQuartic a.val).eval x.val 1 = 0 := by
  obtain ⟨p,hp⟩ := a.property.2
  rcases projectivePoint_eq_infinity_or_affine p with h|⟨x,h⟩
  · exact (ha (RingOfIntegers.coe_injective ((integerQuartic a.val).mem_projectiveRoots_infinity.mp
      (h ▸ hp)))).elim
  have hx := ((integerQuartic a.val).mem_projectiveRoots_affine x).mp (h ▸ hp)
  have hn : x ≠ 0 := by
    intro hz
    apply hb
    apply RingOfIntegers.coe_injective
    rw [hz] at hx
    simpa [integerQuartic,BinaryQuartic.ofCoeffs,BinaryQuartic.eval] using hx
  exact ⟨⟨x,hn,(root_bounds B hB _ a.property.1 ha hb x hn hx).1,
    (root_bounds B hB _ a.property.1 ha hb x hn hx).2,ha,hb⟩,hx⟩

omit [NumberField K] in
theorem root_box_inj (a b : Fin 5 → 𝓞 K) (x : K) (hn : x ≠ 0)
    (ha : (integerQuartic a).eval x 1 = 0) (hb : (integerQuartic b).eval x 1 = 0)
    (h₀ : a 0 = b 0) (h₁ : a 1 = b 1) (h₂ : a 2 = b 2) (h₄ : a 4 = b 4) :
    a = b := by
  have h₃ : a 3 = b 3 := by
    apply RingOfIntegers.coe_injective
    apply mul_right_cancel₀ hn
    simp [integerQuartic,BinaryQuartic.ofCoeffs,BinaryQuartic.eval,h₀,h₁,h₂,h₄] at ha hb
    linear_combination ha - hb
  funext i
  fin_cases i <;> assumption


theorem root_box_packing (B : ℝ) (hB : 1 ≤ B) :
    let T := ↥(integralArchBox (K:=K) B)
    let V := Fin 4 → T
    ∃ f : RootBox K B → V ⊕ V ⊕ (Σ p : V, RootPosition (p 0).val (p 3).val B),
      Function.Injective f := by
  intro T V
  let t (a : RootBox K B) (i : Fin 5) : T := ⟨a.val i,a.property.1 i⟩
  let A (a : RootBox K B) : V := ![t a 1,t a 2,t a 3,t a 4]
  let D (a : RootBox K B) : V := ![t a 0,t a 1,t a 2,t a 3]
  let P (a : RootBox K B) : V := ![t a 0,t a 1,t a 2,t a 4]
  let R (a : RootBox K B) (ha : a.val 0 ≠ 0) (hb : a.val 4 ≠ 0) :
      RootPosition (a.val 0) (a.val 4) B := (root_box_position B hB a ha hb).choose
  refine ⟨fun a => if ha : a.val 0 = 0 then .inl (A a)
    else if hb : a.val 4 = 0 then .inr (.inl (D a)) else .inr (.inr ⟨P a,R a ha hb⟩),?_⟩
  intro a b he
  dsimp only at he
  by_cases ha : a.val 0 = 0 <;> by_cases hb : b.val 0 = 0
  · rw [dite_eq_left ha, dite_eq_left hb] at he
    apply Subtype.ext
    have hw := Sum.inl.inj he
    funext i
    fin_cases i
    · exact ha.trans hb.symm
    · exact congrArg (fun p : V => (p 0).val) hw
    · exact congrArg (fun p : V => (p 1).val) hw
    · exact congrArg (fun p : V => (p 2).val) hw
    · exact congrArg (fun p : V => (p 3).val) hw
  · rw [dite_eq_left ha,dite_eq_right hb] at he
    split at he <;> contradiction
  · rw [dite_eq_right ha,dite_eq_left hb] at he
    split at he <;> contradiction
  rw [dite_eq_right ha,dite_eq_right hb] at he
  by_cases ha' : a.val 4 = 0 <;> by_cases hb' : b.val 4 = 0
  · rw [dite_eq_left ha',dite_eq_left hb'] at he
    apply Subtype.ext
    have hw := Sum.inl.inj (Sum.inr.inj he)
    funext i
    fin_cases i
    · exact congrArg (fun p : V => (p 0).val) hw
    · exact congrArg (fun p : V => (p 1).val) hw
    · exact congrArg (fun p : V => (p 2).val) hw
    · exact congrArg (fun p : V => (p 3).val) hw
    · exact ha'.trans hb'.symm
  · rw [dite_eq_left ha',dite_eq_right hb'] at he
    cases Sum.inr.inj he
  · rw [dite_eq_right ha',dite_eq_left hb'] at he
    cases Sum.inr.inj he
  · rw [dite_eq_right ha',dite_eq_right hb'] at he
    have hw := Sum.inr.inj (Sum.inr.inj he)
    have hp : P a = P b := congrArg Sigma.fst hw
    have hx : (R a ha ha').val = (R b hb hb').val :=
      congrArg (fun p : Σ p : V, RootPosition (p 0).val (p 3).val B => p.2.val) hw
    have hxa := (root_box_position B hB a ha ha').choose_spec
    have hxb := (root_box_position B hB b hb hb').choose_spec
    change (integerQuartic a.val).eval (R a ha ha').val 1 = 0 at hxa
    change (integerQuartic b.val).eval (R b hb hb').val 1 = 0 at hxb
    rw [←hx] at hxb
    exact Subtype.ext (root_box_inj _ _ _ (R a ha ha').property.1 hxa hxb
      (congrArg (fun p : V => (p 0).val) hp)
      (congrArg (fun p : V => (p 1).val) hp)
      (congrArg (fun p : V => (p 2).val) hp)
      (congrArg (fun p : V => (p 3).val) hp))


theorem root_box_card :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B →
      Finite (RootBox K B) ∧
        (Nat.card (RootBox K B):ℝ) ≤ C * B^((55:ℝ)/12 * Module.finrank ℚ K) := by
  let n := Module.finrank ℚ K
  obtain ⟨D,hD,h⟩ := root_position_card (K:=K)
  refine ⟨(1+(3:ℝ)^n)^4*(2+D),by positivity,fun B hB => ?_⟩
  let T := ↥(integralArchBox (K:=K) B)
  let V := Fin 4 → T
  let P (p : V) := RootPosition (p 0).val (p 3).val B
  have h₀ : 0 < B := zero_lt_one.trans_le hB
  let : Finite T := (integralArchBox_finite B h₀.le).to_subtype
  let : Fintype T := Fintype.ofFinite T
  let : Finite ↥(integralArchBox (K:=K) (Real.exp 1)) :=
    (integralArchBox_finite _ (by positivity : 0 ≤ Real.exp 1)).to_subtype
  let : ∀ p : V, Finite (P p) := fun p => Finite.of_injective
    (root_position_code (p 0).val (p 3).val B).choose
    (root_position_code (p 0).val (p 3).val B).choose_spec
  obtain ⟨f,hf⟩ := root_box_packing (K:=K) B hB
  let : Finite (RootBox K B) := Finite.of_injective f hf
  refine ⟨inferInstance,?_⟩
  have hP (p : V) : (Nat.card (P p):ℝ) ≤ D * (B^n)^(1/4:ℝ) := by
    by_cases ha : (p 0).val ≠ 0 ∧ (p 3).val ≠ 0
    · exact (h B hB _ _ ha.1 ha.2 (p 0).property (p 3).property).2
    · let : IsEmpty (P p) := ⟨fun x => ha x.property.2.2.2⟩
      let : Fintype (P p) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero,Nat.cast_zero]
      positivity
  have hT : (Fintype.card T:ℝ) ≤ (1 + 3^n) * B^n := by
    have he := integralArchBoxFinset_card (K:=K) B h₀.le
    rw [add_mul,one_mul,←mul_pow]
    refine le_trans ?_ (add_le_add_left (one_le_pow₀ hB) _)
    unfold integralArchBoxFinset at he
    rw [←Set.ncard_eq_toFinset_card (integralArchBox (K:=K) B)
      (integralArchBox_finite B h₀.le)] at he
    change (Nat.card T:ℝ) ≤ _ at he
    rw [Nat.card_eq_fintype_card] at he
    exact he
  have hV : (Fintype.card V:ℝ) ≤ (1+3^n)^4 * B^(4*n) := by
    unfold V
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm 4 n,pow_mul,←mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
  have hw := Nat.card_le_card_of_injective f hf
  change Nat.card (RootBox K B) ≤ Nat.card (V ⊕ V ⊕ (Σ p : V, P p)) at hw
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma,Nat.card_eq_fintype_card (α:=V)] at hw
  have hk := (Nat.cast_le (α:=ℝ)).mpr hw
  push_cast at hk
  apply hk.trans
  have he : 1 ≤ (B^n)^(1/4:ℝ) := Real.one_le_rpow (one_le_pow₀ hB) (by norm_num)
  calc
    _ ≤ (Fintype.card V:ℝ) * ((2+D)*(B^n)^(1/4:ℝ)) := by
      have hs := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hP p)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
      have hp := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      linarith
    _ ≤ ((1+3^n)^4 * B^(4*n)) * ((2+D)*(B^n)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_right hV (by positivity)
    _ = (1+3^n)^4 * (2+D) * B^((4:ℝ)*n+n*(1/4:ℝ)) := by
      rw [mul_mul_mul_comm,←Real.rpow_natCast_mul h₀.le,←Real.rpow_natCast B (4*n),←Real.rpow_add h₀]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB
      (by unfold n; linarith [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ K)])) (by positivity)


theorem quarticRootExceptionBox_card_direct
    (q : QuarticAdelicClass K) :
    ∃ C : ℝ, 0≤C ∧ ∀ B : ℝ, 2≤B →
      (quarticRootExceptionBox q B).Finite ∧
        (Nat.card (quarticRootExceptionBox q B) : ℝ) ≤
          C * B^((55 : ℝ)/12 * Module.finrank ℚ K) := by
  obtain ⟨C,hC,h⟩ := root_box_card (K:=K)
  obtain ⟨D,d,hD,hd,hclear⟩ := quarticCoefficientBox_clear_denominators q
  let n : ℝ := Module.finrank ℚ K
  let e := (55 : ℝ)/12*n
  have hn : 0<n := by
    dsimp [n]
    exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hD₀ : 0≤D := by linarith
  refine ⟨C * D^e, by positivity, ?_⟩
  intro B hB
  have hB₀ : 0≤B := by linarith
  have hDB : 2≤D*B := hB.trans (le_mul_of_one_le_left hB₀ hD)
  have hDB₀ : 0≤D*B := by positivity
  let S := quarticRootExceptionBox q B
  let T := RootBox K (D*B)
  choose x hnorm hx using fun f : S => hclear B hB₀ f.val f.property.1
  have hroot (f : S) : (BinaryQuartic.ofCoeffs (fun i=>(x f i:K))).projectiveRoots.Nonempty := by
    rw [hx f, BinaryQuartic.projectiveRoots_scaleCoeffs _ _ hd]
    exact f.property.2
  let enc (f : S) : T := ⟨x f, hnorm f, hroot f⟩
  have hi : Function.Injective enc := by
    intro f g he
    have hxfg : x f=x g := congrArg Subtype.val he
    have hfg : f.val.scaleCoeffs d=g.val.scaleCoeffs d := by rw [←hx f,←hx g,hxfg]
    apply Subtype.ext
    rw [← BinaryQuartic.ofCoeffs_coeffs f.val,← BinaryQuartic.ofCoeffs_coeffs g.val]
    congr 1
    funext i
    have hco := congrFun (congrArg BinaryQuartic.coeffs hfg) i
    simpa only [BinaryQuartic.scaleCoeffs_coeffs,mul_right_inj' hd] using hco
  obtain ⟨hT,hb⟩ := h (D*B) (by linarith)
  let : Finite T := hT
  let : Finite S := Finite.of_injective enc hi
  refine ⟨Set.toFinite S, ?_⟩
  have hcard : (Nat.card S : ℝ) ≤ (Nat.card T : ℝ) := by
    exact_mod_cast Nat.card_le_card_of_injective enc hi
  rw [Real.mul_rpow hD₀ hB₀,←mul_assoc] at hb
  exact hcard.trans hb

theorem quarticRootExceptionBox_shell_direct
    (q : QuarticAdelicClass K) (R ρ : ℝ) (hR : 2≤R) (hρ : 0≤ρ) (hsmall : ρ≤1/120) :
    ∃ C : ℝ, 0≤C ∧ ∀ Z : ℝ, 1≤Z →
      (quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))).Finite ∧
      (Nat.card (quarticRootExceptionBox q (R*Z^(quarticBoxExponent K ρ))) : ℝ) ≤
        C * Z^(5/6-1/48 : ℝ) := by
  obtain ⟨C,hC,h⟩ := quarticRootExceptionBox_card_direct q
  let n : ℝ := Module.finrank ℚ K
  let e := (55 : ℝ)/12*n
  have hn : 0<n := by
    dsimp [n]
    exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have hR₀ : 0≤R := by linarith
  refine ⟨C*R^e, by positivity, ?_⟩
  intro Z hZ
  have hZ₀ : 0≤Z := by linarith
  have hb : 0≤quarticBoxExponent K ρ := by
    unfold quarticBoxExponent
    positivity
  have hB : 2≤R*Z^(quarticBoxExponent K ρ) :=
    hR.trans (le_mul_of_one_le_right hR₀ (Real.one_le_rpow hZ hb))
  obtain ⟨hf,he⟩ := h _ hB
  refine ⟨hf,he.trans ?_⟩
  rw [Real.mul_rpow hR₀ (Real.rpow_nonneg hZ₀ _), ← Real.rpow_mul hZ₀, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ ?_) (by positivity)
  change (1/6+ρ)/n * ((55 : ℝ)/12*n)≤_
  calc
    _ = (55 : ℝ)/12*(1/6+ρ) := by field_simp
    _ ≤ _ := by linarith
end SelmerRank.HigherRecord

