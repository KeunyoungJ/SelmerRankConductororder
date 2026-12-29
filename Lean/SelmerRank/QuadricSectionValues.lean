import SelmerRank.QuadricSectionInvariants

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Matrix MvPolynomial
open scoped Classical

namespace SelmerRank
theorem quadricSection_resolvent_charZero {F : Type} [Field F] [CharZero F] (A B : F) :
    quadricResolventQuartic (quadricCoordinates (SectionKernel.quadricSection A B)).1
      (quadricCoordinates (SectionKernel.quadricSection A B)).2 =
      ⟨0,64,0,64*A,64*B⟩ := by
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricResolvent]
  have hm : x • (quadricCoordinates (SectionKernel.quadricSection A B)).1+
      y • (quadricCoordinates (SectionKernel.quadricSection A B)).2 =
      !![-2*B*y,-A*y,0,x;
        -A*y,-2*x,0,-y;
        0,0,2*y,0;
        x,-y,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadricCoordinates,SectionKernel.quadricSection,
      Matrix.add_apply,smul_eq_mul] <;> ring
  let M : Matrix (Fin 4) (Fin 4) F := !![-2*B*y,-A*y,0,x;-A*y,-2*x,0,-y;0,0,2*y,0;x,-y,0,0]
  have hs : M.submatrix (Fin.succAbove (2:Fin 4)) (Fin.succAbove (2:Fin 4)) =
      !![-2*B*y,-A*y,x;-A*y,-2*x,-y;x,-y,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hm]
  change 16*M.det=_
  rw [Matrix.det_succ_row M (2:Fin 4),Finset.sum_eq_single (2:Fin 4)]
  · rw [hs,Matrix.det_fin_three]
    simp [M,BinaryQuartic.eval]
    ring
  · intro j _ hj
    have hzero : M 2 j=0 := by fin_cases j <;> first | rfl | exact (hj rfl).elim
    rw [hzero,mul_zero,zero_mul]
  · simp

/-- The section values use the doubled Gram matrices, giving the
actual normalizations 2^12*3^4 and 2^18*3^6. -/
theorem quadricSection_resolvent {R : Type} [CommRing R] (A B : R) :
    quadricResolventQuartic (quadricCoordinates (SectionKernel.quadricSection A B)).1
      (quadricCoordinates (SectionKernel.quadricSection A B)).2 =
      ⟨0,64,0,64*A,64*B⟩ := by
  let U := MvPolynomial (Fin 2) ℤ
  let F := FractionRing U
  let φ : U→+*F := algebraMap U F
  let x : U := X 0
  let y : U := X 1
  have hmap {S T : Type} [CommRing S] [CommRing T] (ψ : S→+*T) (a b : S) :
      (fun i=>ψ (SectionKernel.quadricSection a b i))=SectionKernel.quadricSection (ψ a) (ψ b) := by
    funext i
    fin_cases i <;> simp [SectionKernel.quadricSection,map_ofNat]
  have h := quadricSection_resolvent_charZero (φ x) (φ y)
  let f := quadricResolventQuartic (quadricCoordinates (SectionKernel.quadricSection x y)).1
    (quadricCoordinates (SectionKernel.quadricSection x y)).2
  have hF : f.map φ=(⟨0,64,0,64*x,64*y⟩ : BinaryQuartic U).map φ := by
    unfold f
    rw [quadricResolventQuartic_map]
    have he := quadricCoordinates_map (SectionKernel.quadricSection x y) φ
    rw [hmap] at he
    have hq₁ : (quadricCoordinates (SectionKernel.quadricSection x y)).1.map φ=
        (quadricCoordinates (SectionKernel.quadricSection (φ x) (φ y))).1 := (congrArg Prod.fst he).symm
    have hq₂ : (quadricCoordinates (SectionKernel.quadricSection x y)).2.map φ=
        (quadricCoordinates (SectionKernel.quadricSection (φ x) (φ y))).2 := (congrArg Prod.snd he).symm
    rw [hq₁,hq₂,h]
    simp [BinaryQuartic.map,map_ofNat]
  have hU : f=(⟨0,64,0,64*x,64*y⟩ : BinaryQuartic U) := by
    apply BinaryQuartic.eq_of_coeff_eq <;> apply IsFractionRing.injective U F
    · exact congrArg BinaryQuartic.a₀ hF
    · exact congrArg BinaryQuartic.a₁ hF
    · exact congrArg BinaryQuartic.a₂ hF
    · exact congrArg BinaryQuartic.a₃ hF
    · exact congrArg BinaryQuartic.a₄ hF
  let ψ : U→+*R := eval₂Hom (Int.castRingHom R) ![A,B]
  have hx : ψ x=A := eval₂Hom_X' _ _ _
  have hy : ψ y=B := eval₂Hom_X' _ _ _
  have he := congrArg (fun f : BinaryQuartic U=>f.map ψ) hU
  change (quadricResolventQuartic (quadricCoordinates (SectionKernel.quadricSection x y)).1
    (quadricCoordinates (SectionKernel.quadricSection x y)).2).map ψ=_ at he
  rw [quadricResolventQuartic_map] at he
  have hxy := quadricCoordinates_map (SectionKernel.quadricSection x y) ψ
  rw [hmap,hx,hy] at hxy
  have hq₁ : (quadricCoordinates (SectionKernel.quadricSection x y)).1.map ψ=
      (quadricCoordinates (SectionKernel.quadricSection A B)).1 := (congrArg Prod.fst hxy).symm
  have hq₂ : (quadricCoordinates (SectionKernel.quadricSection x y)).2.map ψ=
      (quadricCoordinates (SectionKernel.quadricSection A B)).2 := (congrArg Prod.snd hxy).symm
  rw [hq₁,hq₂] at he
  simpa [BinaryQuartic.map,hx,hy,map_ofNat] using he

theorem quadricSection_invariant_values {R : Type} [CommRing R] (A B : R) :
    quadricDeltaStarInvariantPair.evalA (SectionKernel.quadricSection A B)=331776*A ∧
      quadricDeltaStarInvariantPair.evalB (SectionKernel.quadricSection A B)=191102976*B := by
  rw [(quadricInvariantPair_eval _).1,(quadricInvariantPair_eval _).2,quadricSection_resolvent]
  constructor <;> simp [BinaryQuartic.I,BinaryQuartic.J] <;> ring

end SelmerRank
