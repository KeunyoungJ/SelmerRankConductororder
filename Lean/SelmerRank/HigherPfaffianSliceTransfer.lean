import SelmerRank.HigherPfaffianSliceJet

/-! Divisibility on all coefficients from the five-parameter slice.
The polynomial action over the integers is evaluated before reduction modulo the divisor. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Matrix MvPolynomial
open scoped Classical Polynomial
namespace SelmerRank.HigherRecord
variable {R : Type} [CommRing R]

def TraceRelative (P : SliceRing ℤ) (d : ℕ) : Prop :=
  ∀ {T : Type} [CommRing T] [IsDomain T] [CharZero T] (x : Fin 50 → T)
    (g h : Matrix (Fin 5) (Fin 5) T), g.det ≠ 0 → h.det ≠ 0 →
    pfaffianInvariantEval P (pfaffianActionMatrix g h *ᵥ x) =
      (g.det * h.det^2)^d * pfaffianInvariantEval P x

theorem trace_relative_power (d : ℕ) (hd : 0 < d) : TraceRelative (tracePolynomial d) d := by
  intro T _ _ _ x g h hg hh
  exact trace_action_domain x g h hg hh d hd

theorem trace_relative_discriminant : TraceRelative pfaffianDiscriminantPolynomial 12 := by
  intro T _ _ _ x g h hg hh
  unfold pfaffianInvariantEval
  rw [pfaffianDiscriminantPolynomial_eval,pfaffianDiscriminantPolynomial_eval]
  exact pfaffianActionMatrix_charZero_relative HigherSiegel.pfaffian_relative x g h hg hh

theorem trace_relative_all (P : SliceRing ℤ) (d : ℕ) (hP : TraceRelative P d)
    {B : Type} [CommRing B] [IsDomain B] [CharZero B] (φ : B →+* R) (hs : Function.Surjective φ)
    (x : Fin 50 → R) (g h : Matrix (Fin 5) (Fin 5) R) :
    pfaffianInvariantEval P (pfaffianActionMatrix g h *ᵥ x) =
      (g.det * h.det^2)^d * pfaffianInvariantEval P x := by
  choose x₀ hx using fun i => hs (x i)
  choose g₀ hg using fun i j => hs (g i j)
  choose h₀ hh using fun i j => hs (h i j)
  let v := Polynomial.C (R:=B)
  let L (A : Matrix (Fin 5) (Fin 5) B) := slicePerturbation (A - 1)
  let G := L (Matrix.of g₀)
  let H := L (Matrix.of h₀)
  have hn (A : Matrix (Fin 5) (Fin 5) B) : (L A).det ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.evalRingHom 0) he
    rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,show (L A).map (Polynomial.evalRingHom 0) = 1 by
      ext i j
      simp [L,slicePerturbation,Matrix.one_apply,Polynomial.coe_evalRingHom]
      split <;> simp,det_one] at h0
    exact one_ne_zero h0
  let ψ := Polynomial.eval₂RingHom φ 1
  have hL (A : Matrix (Fin 5) (Fin 5) B) : (L A).map ψ = A.map φ := by
    ext i j
    simp [L,slicePerturbation,ψ,Matrix.one_apply]
  have he := congrArg ψ (hP (fun i => v (x₀ i)) G H (hn _) (hn _))
  rw [pfaffianInvariantEval_map,map_mul,map_pow,map_mul,map_pow,
    pfaffianInvariantEval_map] at he
  change pfaffianInvariantEval P (ψ ∘ (pfaffianActionMatrix G H *ᵥ fun i => v (x₀ i))) =
    (ψ G.det * ψ H.det ^ 2)^d * pfaffianInvariantEval P (ψ ∘ fun i => v (x₀ i)) at he
  rw [show ψ ∘ (pfaffianActionMatrix G H *ᵥ fun i => v (x₀ i)) =
      (pfaffianActionMatrix G H).map ψ *ᵥ (ψ ∘ fun i => v (x₀ i)) by funext i; exact ψ.map_mulVec _ _ _,
    pfaffianActionMatrix_map,RingHom.map_det,
    RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,hL,hL] at he
  rw [show (Matrix.of g₀).map φ = g by ext i j; exact hg i j,
    show (Matrix.of h₀).map φ = h by ext i j; exact hh i j,
    show ψ ∘ (fun i => v (x₀ i)) = x by funext i; simp [ψ,v,hx]] at he
  exact he


theorem trace_relative_surfaced (P : SliceRing ℤ) (d : ℕ) (hP : TraceRelative P d)
    {B : Type} [CommRing B] [IsDomain B] [CharZero B] (φ : B →+* R) (hs : Function.Surjective φ)
    (x : Fin 50 → R) (g h : Matrix (Fin 5) (Fin 5) R)
    (hx : pfaffianInvariantEval P x = 0) :
    pfaffianInvariantEval P (pfaffianActionMatrix g h *ᵥ x) = 0 := by
  rw [trace_relative_all P d hP φ hs,hx,mul_zero]

theorem trace_slice_divisible (P : SliceRing ℤ) (d n : ℕ) (hP : TraceRelative P d)
    (u : ZMod n) (hu : 5 * u = 1)
    (h : ∀ (T : Type) [CommRing T] [IsDomain T] [CharZero T] (z : Fin 5 → T),
      ∃ b : T, pfaffianInvariantEval P (traceSlice z) = n * b) :
    MvPolynomial.C (n:ℤ) ∣ P := by
  let A := Polynomial (SliceRing (ZMod n))
  let B := Polynomial (SliceRing ℤ)
  let φ : B →+* A := Polynomial.mapRingHom (MvPolynomial.map (Int.castRingHom (ZMod n)))
  have hs : Function.Surjective φ :=
    Polynomial.map_surjective (MvPolynomial.map (Int.castRingHom (ZMod n)))
      (MvPolynomial.map_surjective (Int.castRingHom (ZMod n)) (ZMod.intCast_surjective (n:=n)))
  let z : Fin 5 → A := fun i => Polynomial.X * Polynomial.C (traceLiftSlice (sliceDirection u) i)
  have hz : pfaffianInvariantEval P (traceSlice z) = 0 := by
    choose z₀ hz₀ using fun i => hs (z i)
    obtain ⟨b,hb⟩ := h B z₀
    have he := congrArg φ hb
    rw [pfaffianInvariantEval_map,trace_slice_map,show (fun i => φ (z₀ i)) = z from funext hz₀,
      map_mul,map_natCast,show (n:A) = 0 from by rw [←map_natCast (Polynomial.C.comp (MvPolynomial.C (σ:=Fin 50) (R:=ZMod n))),ZMod.natCast_self,map_zero],zero_mul] at he
    exact he
  rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod n)) (n:ℤ)
    (fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z n)]
  apply slice_path_zero u hu
  unfold sliceEval
  rw [MvPolynomial.eval₂Hom_map_hom]
  have hc : (Polynomial.C.comp MvPolynomial.C).comp (Int.castRingHom (ZMod n)) = Int.castRingHom A :=
    Subsingleton.elim _ _
  rw [hc]
  rw [show MvPolynomial.eval₂Hom (Int.castRingHom A) (slicePath u) P =
      pfaffianInvariantEval P (slicePath u) from MvPolynomial.eval₂_eq_eval_map _ _ _]
  exact trace_relative_surfaced P d hP φ hs _ _ _ hz


theorem trace_initial_divisibility :
    C (17024:ℤ) ∣ tracePolynomial 4 ∧ C (525312:ℤ) ∣ tracePolynomial 6 ∧
      C (32:ℤ) ∣ pfaffianDiscriminantPolynomial := by
  refine ⟨trace_slice_divisible _ 4 17024 (trace_relative_power 4 (by decide)) 3405 (by decide) ?_,
    trace_slice_divisible _ 6 525312 (trace_relative_power 6 (by decide)) 210125 (by decide) ?_,
    trace_slice_divisible _ 12 32 trace_relative_discriminant 13 (by decide) ?_⟩
  · intro T _ _ _ z
    refine ⟨5 * sliceC₄ z,?_⟩
    rw [(slice_values_domain z).1]
    norm_num
    ring
  · intro T _ _ _ z
    refine ⟨25 * sliceC₆ z,?_⟩
    rw [(slice_values_domain z).2.1]
    norm_num
    ring
  · intro T _ _ _ z
    refine ⟨sliceDiscriminant z,?_⟩
    unfold pfaffianInvariantEval
    rw [pfaffianDiscriminantPolynomial_eval,(slice_values_domain z).2.2]
    norm_num


theorem slice_perturbation_det {A : Type} [CommRing A] [Nontrivial A]
    (G : Matrix (Fin 5) (Fin 5) A) : (slicePerturbation G).det ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.evalRingHom 0) h
  rw [map_zero,RingHom.map_det,RingHom.mapMatrix_apply,
    show (slicePerturbation G).map (Polynomial.evalRingHom 0) = 1 by
      ext i j
      simp [slicePerturbation,Matrix.one_apply,Polynomial.coe_evalRingHom]
      split <;> simp,det_one] at he
  exact one_ne_zero he

theorem trace_relation_eval {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    (z : Fin 5 → T) (G H : Matrix (Fin 5) (Fin 5) T) (hg : G.det ≠ 0) (hh : H.det ≠ 0) :
    let x := pfaffianActionMatrix G H *ᵥ traceSlice z
    (13132800:T)^2 * pfaffianInvariantEval (tracePolynomial 4) x ^ 3 -
      (85120:T)^3 * pfaffianInvariantEval (tracePolynomial 6) x ^ 2 =
      ((13132800:T)^2 * (85120:T)^3 * 54) * pfaffianInvariantEval pfaffianDiscriminantPolynomial x := by
  intro x
  have h₄ := trace_relative_power 4 (by decide) (traceSlice z) G H hg hh
  have h₆ := trace_relative_power 6 (by decide) (traceSlice z) G H hg hh
  have hD := trace_relative_discriminant (traceSlice z) G H hg hh
  have hv := slice_values_domain z
  rw [hv.1] at h₄
  rw [hv.2.1] at h₆
  rw [show pfaffianInvariantEval pfaffianDiscriminantPolynomial (traceSlice z) =
    pfaffianDiscriminant (traceSlice z) from pfaffianDiscriminantPolynomial_eval _,hv.2.2] at hD
  unfold x
  rw [h₄,h₆,hD]
  linear_combination (13132800:T)^2 * (85120:T)^3 * (G.det*H.det^2)^12 * slice_relation z


theorem trace_relation_polynomial :
    (C (13132800:ℤ))^2 * tracePolynomial 4 ^ 3 - (C (85120:ℤ))^3 * tracePolynomial 6 ^ 2 =
      ((C (13132800:ℤ))^2 * (C (85120:ℤ))^3 * C 54) * pfaffianDiscriminantPolynomial := by
  let P := (C (13132800:ℤ))^2 * tracePolynomial 4 ^ 3 - (C (85120:ℤ))^3 * tracePolynomial 6 ^ 2 -
    ((C (13132800:ℤ))^2 * (C (85120:ℤ))^3 * C 54) * pfaffianDiscriminantPolynomial
  apply sub_eq_zero.mp
  change P = 0
  let φ := Int.castRingHom ℚ
  apply MvPolynomial.map_injective φ (Int.cast_injective (α:=ℚ))
  rw [map_zero]
  apply slice_path_zero (1/5 : ℚ) (by norm_num)
  let A := Polynomial (SliceRing ℚ)
  let u := (1/5 : ℚ)
  let v := slicePath u
  have he : sliceEval v (P.map φ) = pfaffianInvariantEval P v := by
    unfold sliceEval pfaffianInvariantEval
    rw [MvPolynomial.eval₂Hom_map_hom,show (Polynomial.C.comp MvPolynomial.C).comp φ = Int.castRingHom A
      from Subsingleton.elim _ _,←MvPolynomial.eval₂_eq_eval_map]
    rfl
  change sliceEval v (P.map φ) = 0
  rw [he]
  have h : (13132800:A)^2 * pfaffianInvariantEval (tracePolynomial 4) v ^ 3 -
      (85120:A)^3 * pfaffianInvariantEval (tracePolynomial 6) v ^ 2 =
      ((13132800:A)^2 * (85120:A)^3 * 54) * pfaffianInvariantEval pfaffianDiscriminantPolynomial v :=
    trace_relation_eval _ _ _ (slice_perturbation_det (traceLiftLeft (sliceDirection u)))
      (slice_perturbation_det (traceLiftRight (sliceDirection u)))
  unfold P pfaffianInvariantEval
  simp only [map_sub,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.eval_C,Int.coe_castRingHom,
    Int.cast_ofNat]
  exact sub_eq_zero.mpr h


theorem trace_small_relation (u v : SliceRing ℤ)
    (h₄ : tracePolynomial 4 = C (17024:ℤ) * u)
    (h₆ : tracePolynomial 6 = C (525312:ℤ) * v) :
    5 * u^3 - v^2 = 625 * 54 * pfaffianDiscriminantPolynomial := by
  have h := trace_relation_polynomial
  rw [h₄,h₆] at h
  norm_num at h
  apply mul_left_cancel₀ (show (85120:SliceRing ℤ)^3 * 525312^2 ≠ 0 by norm_num)
  linear_combination h

theorem trace_five_dvd (P : SliceRing ℤ) (d : ℕ) (hd : 0 < d) (hp : C (5:ℤ) ∣ P^d) :
    C (5:ℤ) ∣ P := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ := Int.castRingHom (ZMod 5)
  have h : ∀ z : ℤ, φ z = 0 ↔ 5 ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z 5
  rw [C_dvd_iff_map_hom_eq_zero φ _ h,map_pow] at hp
  rw [C_dvd_iff_map_hom_eq_zero φ _ h]
  exact (pow_eq_zero_iff hd.ne').mp hp


theorem trace_integral_pair (u v : SliceRing ℤ)
    (h : 5 * u^3 - v^2 = 625 * 54 * pfaffianDiscriminantPolynomial) :
    ∃ a b : SliceRing ℤ, u = 5 * a ∧ v = 25 * b ∧
      a^3 - b^2 = 54 * pfaffianDiscriminantPolynomial := by
  obtain ⟨v₁,hv⟩ := trace_five_dvd v 2 (by decide)
    ⟨u^3 - 125 * 54 * pfaffianDiscriminantPolynomial,by norm_num; linear_combination -h⟩
  norm_num at hv
  rw [hv] at h
  have h₁ : u^3 - 5 * v₁^2 = 125 * 54 * pfaffianDiscriminantPolynomial := by
    apply mul_left_cancel₀ (show (5:SliceRing ℤ) ≠ 0 by norm_num)
    linear_combination h
  obtain ⟨a,ha⟩ := trace_five_dvd u 3 (by decide)
    ⟨v₁^2 + 25 * 54 * pfaffianDiscriminantPolynomial,by norm_num; linear_combination h₁⟩
  norm_num at ha
  rw [ha] at h₁
  have h₂ : 25*a^3 - v₁^2 = 25 * 54 * pfaffianDiscriminantPolynomial := by
    apply mul_left_cancel₀ (show (5:SliceRing ℤ) ≠ 0 by norm_num)
    linear_combination h₁
  obtain ⟨b,hb⟩ := trace_five_dvd v₁ 2 (by decide)
    ⟨5 * (a^3 - 54 * pfaffianDiscriminantPolynomial),by norm_num; linear_combination -h₂⟩
  norm_num at hb
  rw [hb] at h₂
  refine ⟨a,b,ha,by rw [hv,hb]; ring,?_⟩
  apply mul_left_cancel₀ (show (25:SliceRing ℤ) ≠ 0 by norm_num)
  linear_combination h₂


theorem trace_integral_invariants :
    ∃ c4 c6 Δ : SliceRing ℤ,
      tracePolynomial 4 = C (85120:ℤ) * c4 ∧ tracePolynomial 6 = C (13132800:ℤ) * c6 ∧
      pfaffianDiscriminantPolynomial = C (32:ℤ) * Δ ∧ c4^3 - c6^2 = C (1728:ℤ) * Δ := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨Δ,hΔ⟩⟩ := trace_initial_divisibility
  obtain ⟨a,b,ha,hb,he⟩ := trace_integral_pair _ _ (trace_small_relation u v hu hv)
  refine ⟨a,b,Δ,?_,?_,hΔ,?_⟩
  · rw [hu,ha]
    norm_num
    ring
  · rw [hv,hb]
    norm_num
    ring
  · rw [he,hΔ]
    norm_num
    ring

theorem pfaffian_integral_invariants_direct : FisherPfaffianIntegralInvariantsInput := by
  obtain ⟨a,b,Δ,_,_,hΔ,he⟩ := trace_integral_invariants
  refine ⟨a,b,1,Or.inl rfl,?_⟩
  rw [he,hΔ]
  norm_num
  ring

end SelmerRank.HigherRecord
