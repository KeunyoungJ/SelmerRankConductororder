import SelmerRank.RegularFiberDirections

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
abbrev Mat (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R

structure Action (m l d : ℕ) where
  act : ∀ {R : Type} [CommRing R], Mat m R → Mat l R → Mat d R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : Mat m R) (h : Mat l R), (act g h).map φ = act (g.map φ) (h.map φ)

def rightDiagonal {m : ℕ} (i : Fin m) (a : k) : Mat m (TrivSqZeroExt k k) :=
  Matrix.diagonal (fun j => if j=i then (1+inr a : TrivSqZeroExt k k) else 1)

theorem rightDiagonal_fst (i : Fin m) (a : k) :
    dualMatrixFst (rightDiagonal i a) = 1 := by
  ext j l
  by_cases h : j=l
  · subst l
    simp only [dualMatrixFst,rightDiagonal,diagonal_apply_eq,one_apply_eq]
    by_cases hj : j=i
    · rw [ite_eq_left hj]; simp
    · rw [ite_eq_right hj]; rfl
  · simp [dualMatrixFst,rightDiagonal,diagonal_apply_ne _ h,one_apply_ne h]

theorem rightDiagonal_det (i : Fin m) (a : k) :
    (rightDiagonal i a).det = (1+inr a : TrivSqZeroExt k k) := by
  rw [rightDiagonal,Matrix.det_diagonal,Finset.prod_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hj; simp [hj]
  · simp

theorem direction_fst (g : Mat m k) (u : Mat m (TrivSqZeroExt k k))
    (hu : dualMatrixFst u=1) :
    dualMatrixFst (g.map (inlHom k k)*u)=g := by
  rw [dualMatrixFst_mul,hu,Matrix.mul_one]
  rfl

theorem direction_det (g : Mat m k) (hg : g.det=1) (u : Mat m (TrivSqZeroExt k k)) :
    (g.map (inlHom k k)*u).det=u.det := by
  rw [Matrix.det_mul,show (g.map (inlHom k k)).det=(inlHom k k) g.det from
    ((inlHom k k).map_det g).symm,hg,map_one,one_mul]

abbrev Entry (m l : ℕ) := (Fin m × Fin m) ⊕ (Fin l × Fin l)

def pack (u : Entry m l ≃ Fin n) (g : Mat m R) (h : Mat l R) (i : Fin n) : R :=
  Sum.elim (fun z => g z.1 z.2) (fun z => h z.1 z.2) (u.symm i)

omit [CommRing R] in
theorem pack_left (u : Entry m l ≃ Fin n) (g : Mat m R) (h : Mat l R) (i j : Fin m) :
    pack u g h (u (Sum.inl (i,j))) = g i j := by simp [pack]

omit [CommRing R] in
theorem pack_right (u : Entry m l ≃ Fin n) (g : Mat m R) (h : Mat l R) (i j : Fin l) :
    pack u g h (u (Sum.inr (i,j))) = h i j := by simp [pack]

omit [CommRing R] in
theorem pack_inj (u : Entry m l ≃ Fin n) (g g' : Mat m R) (h h' : Mat l R)
    (he : pack u g h=pack u g' h') : g=g' ∧ h=h' := by
  constructor
  · ext i j
    rw [←pack_left u g h,←pack_left u g' h',he]
  · ext i j
    rw [←pack_right u g h,←pack_right u g' h',he]

theorem pack_dual (u : Entry m l ≃ Fin n)
    (g : Mat m k) (h : Mat l k)
    (U : Mat m (TrivSqZeroExt k k)) (V : Mat l (TrivSqZeroExt k k))
    (hU : dualMatrixFst U=1) (hV : dualMatrixFst V=1) (i : Fin n) :
    (pack u (g.map (inlHom k k)*U) (h.map (inlHom k k)*V) i).fst=pack u g h i := by
  obtain ⟨z,rfl⟩ := u.surjective i
  rcases z with ⟨i,j⟩|⟨i,j⟩
  · rw [pack_left,pack_left]
    exact congrFun (congrFun (direction_fst g U hU) i) j
  · rw [pack_right,pack_right]
    exact congrFun (congrFun (direction_fst h V hV) i) j

abbrev Coeff (d : ℕ) := MvPolynomial (Fin d) ℤ

def system (A : Action m l d) (u : Entry m l ≃ Fin n)
    (e : Fin r ⊕ Fin 2 ≃ Fin n) (J : Fin r → Fin d) (i : Fin n) :
    MvPolynomial (Fin n) (Coeff d) :=
  let G : Mat m (MvPolynomial (Fin n) (Coeff d)) := fun a b => X (u (Sum.inl (a,b)))
  let H : Mat l (MvPolynomial (Fin n) (Coeff d)) := fun a b => X (u (Sum.inr (a,b)))
  Sum.elim (fun j => (A.act G H *ᵥ (fun t => C (X t))) (J j))
    (fun z => if z=0 then G.det else H.det) (e.symm i)

theorem system_eval (A : Action m l d) (u : Entry m l ≃ Fin n)
    (e : Fin r ⊕ Fin 2 ≃ Fin n) (J : Fin r → Fin d)
    (φ : Coeff d →+* R) (g : Mat m R) (h : Mat l R) (i : Fin n) :
    eval₂ φ (pack u g h) (system A u e J i) =
    Sum.elim (fun j => (A.act g h *ᵥ (fun t => φ (X t))) (J j))
      (fun z => if z=0 then g.det else h.det) (e.symm i) := by
  let ψ := eval₂Hom φ (pack u g h)
  let G : Mat m (MvPolynomial (Fin n) (Coeff d)) := fun a b => X (u (Sum.inl (a,b)))
  let H : Mat l (MvPolynomial (Fin n) (Coeff d)) := fun a b => X (u (Sum.inr (a,b)))
  have hG : G.map ψ = g := by
    ext i j
    rw [Matrix.map_apply]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (pack_left u g h i j)
  have hH : H.map ψ = h := by
    ext i j
    rw [Matrix.map_apply]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (pack_right u g h i j)
  have hx : ψ ∘ (fun t : Fin d => C (X t)) = (fun t => φ (X t)) :=
    funext fun t => MvPolynomial.eval₂Hom_C _ _ _
  unfold system
  cases e.symm i with
  | inl j =>
    change ψ ((A.act G H *ᵥ (fun t => C (X t))) (J j))=_
    rw [ψ.map_mulVec,A.natural,hG,hH,hx]
    rfl
  | inr j =>
    simp only [Sum.elim_inr]
    split
    · change ψ G.det=g.det
      rw [ψ.map_det]
      exact congrArg Matrix.det hG
    · change ψ H.det=h.det
      rw [ψ.map_det]
      exact congrArg Matrix.det hH

def HasDirections (A : Action m l d) (b : Fin d→k)
    (T : Matrix (Fin d) (Fin r) k) : Prop :=
  ∀ j : Fin r, ∃ (U : Mat m (TrivSqZeroExt k k)) (V : Mat l (TrivSqZeroExt k k)),
    dualMatrixFst U=1 ∧ dualMatrixFst V=1 ∧ U.det=1 ∧ V.det=1 ∧
    ∀ i, ((A.act U V *ᵥ (fun t => inlHom k k (b t))) i).snd=T i j

def RightCompatible (A : Action m l d) (k : Type) [Field k] : Prop :=
  ∀ (g : Mat m k) (h : Mat l k) (U : Mat m (TrivSqZeroExt k k)) (V : Mat l (TrivSqZeroExt k k)),
    A.act (g.map (inlHom k k)*U) (h.map (inlHom k k)*V) =
      A.act U V * (A.act g h).map (inlHom k k)

theorem target_bound (A : Action m l d) (u : Entry m l ≃ Fin n)
    (e : Fin r ⊕ Fin 2 ≃ Fin n) (i₀ : Fin m) (j₀ : Fin l) :
    ∃ M : ℕ, ∀ {k S : Type} [Field k], RightCompatible A k →
      ∀ (a b : Fin d→k) (T : Matrix (Fin d) (Fin r) k)
        (J : Fin r→Fin d), (T.submatrix J id).det ≠ 0 →
        HasDirections A b T →
        ∀ (g : S→Mat m k) (h : S→Mat l k),
          (∀ s,(g s).det=1) → (∀ s,(h s).det=1) →
          (∀ s,A.act (g s) (h s) *ᵥ a=b) →
          ∃ L : Finset S, L.card ≤ M ∧ ∀ s, ∃ t ∈ L, g s=g t ∧ h s=h t := by
  choose M hM using fun J : Fin r→Fin d => regularFiber_code_list (system A u e J) e
  refine ⟨∑ J,M J,?_⟩
  intro k S _ hmul a b T J hT hdir g h hg hh hb
  let φ : Coeff d→+*k := eval₂Hom (Int.castRingHom k) a
  let f (s : S) := pack u (g s) (h s)
  let y (i : Fin n) := Sum.elim (fun j => b (J j)) (fun _ => 1) (e.symm i)
  have hφ (t : Fin d) : φ (X t) = a t := MvPolynomial.eval₂Hom_X' _ _ _
  have hbase (s : S) (i : Fin n) : eval (f s) (MvPolynomial.map φ (system A u e J i))=y i := by
    dsimp only [f,y]
    rw [←eval₂_eq_eval_map,system_eval]
    simp only [hφ,hg,hh,hb,ite_self]
  let W (s : S) (U : Mat m (TrivSqZeroExt k k)) (V : Mat l (TrivSqZeroExt k k)) :=
    pack u ((g s).map (inlHom k k)*U) ((h s).map (inlHom k k)*V)
  have hbot (s : S) (U : Mat m (TrivSqZeroExt k k)) (V : Mat l (TrivSqZeroExt k k)) (i : Fin 2) :
      fiberDualDerivative φ (W s U V) (system A u e J (e (Sum.inr i)))=
        (if i=0 then U.det else V.det).snd := by
    unfold fiberDualDerivative W
    rw [system_eval,e.symm_apply_apply,Sum.elim_inr,
      direction_det _ (hg s),direction_det _ (hh s)]
  have htop (s : S) (U : Mat m (TrivSqZeroExt k k)) (V : Mat l (TrivSqZeroExt k k)) (i : Fin r) :
      fiberDualDerivative φ (W s U V) (system A u e J (e (Sum.inl i)))=
        ((A.act U V *ᵥ (fun t => inlHom k k (b t))) (J i)).snd := by
    have hact : (A.act (g s) (h s)).map (inlHom k k) *ᵥ
        (fun t => inlHom k k (a t)) = fun t => inlHom k k (b t) := by
      rw [←hb s]
      funext t
      exact ((inlHom k k).map_mulVec (A.act (g s) (h s)) a t).symm
    unfold fiberDualDerivative W
    rw [system_eval,e.symm_apply_apply,Sum.elim_inl,hmul,←mulVec_mulVec]
    simp only [RingHom.comp_apply,hφ,hact]
  have hs := hM J φ f y (T.submatrix J id) hT hbase
  have hleft : ∀ s : S,∀ j : Fin r, ∃ z : Fin n → TrivSqZeroExt k k,
      (∀ i, (z i).fst = f s i) ∧
      (∀ i, fiberDualDerivative φ z (system A u e J (e (Sum.inl i))) = T (J i) j) ∧
      (∀ i, fiberDualDerivative φ z (system A u e J (e (Sum.inr i))) = 0) := by
    intro s j
    obtain ⟨U,V,hu,hv,hu',hv',hTj⟩ := hdir j
    refine ⟨W s U V,pack_dual _ _ _ _ _ hu hv,?_,?_⟩
    · intro i
      rw [htop,hTj]
    · intro i
      rw [hbot,hu',hv',ite_self]
      rfl
  have hright : ∀ s : S,∀ j : Fin 2, ∃ z : Fin n → TrivSqZeroExt k k,
      (∀ i, (z i).fst = f s i) ∧
      (∀ i, fiberDualDerivative φ z (system A u e J (e (Sum.inr i))) = if i=j then 1 else 0) := by
    intro s j
    let U := rightDiagonal i₀ (if j=0 then (1:k) else 0)
    let V := rightDiagonal j₀ (if j=1 then (1:k) else 0)
    refine ⟨W s U V,pack_dual _ _ _ _ _ (rightDiagonal_fst ..) (rightDiagonal_fst ..),?_⟩
    intro i
    rw [hbot]
    dsimp only [U,V]
    rw [rightDiagonal_det,rightDiagonal_det]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨L,hL,hf⟩ := hs hleft hright
  refine ⟨L,hL.trans (Finset.single_le_sum (f:=M) (fun i _ => Nat.zero_le _) (Finset.mem_univ J)),?_⟩
  intro s
  obtain ⟨t,ht,hst⟩ := hf s
  exact ⟨t,ht,pack_inj u _ _ _ _ hst⟩

theorem Action.mul_of_field (A : Action m l d)
    (hf : ∀ (F : Type) [Field F] [CharZero F] (g g' : Mat m F) (h h' : Mat l F),
      A.act g' h' * A.act g h = A.act (g*g') (h*h'))
    (g g' : Mat m R) (h h' : Mat l R) :
    A.act g' h' * A.act g h=A.act (g*g') (h*h') := by
  let U := MvPolynomial (Entry m l ⊕ Entry m l) ℤ
  let F := FractionRing U
  let φ := algebraMap U F
  let G : Mat m U := fun i j => X (Sum.inl (Sum.inl (i,j)))
  let H : Mat l U := fun i j => X (Sum.inl (Sum.inr (i,j)))
  let G' : Mat m U := fun i j => X (Sum.inr (Sum.inl (i,j)))
  let H' : Mat l U := fun i j => X (Sum.inr (Sum.inr (i,j)))
  have hh : A.act G' H' * A.act G H=A.act (G*G') (H*H') := by
    apply Matrix.ext
    intro i j
    apply IsFractionRing.injective U F
    change ((A.act G' H' * A.act G H).map φ) i j = ((A.act (G*G') (H*H')).map φ) i j
    rw [Matrix.map_mul,A.natural,A.natural,A.natural,Matrix.map_mul,Matrix.map_mul,hf]
  let z (B : Mat m R) (C : Mat l R) : Entry m l → R :=
    Sum.elim (fun ij => B ij.1 ij.2) (fun ij => C ij.1 ij.2)
  let ψ : U→+*R := eval₂Hom (Int.castRingHom R) (Sum.elim (z g h) (z g' h'))
  have hG : G.map ψ=g := Matrix.ext fun i j=>MvPolynomial.eval₂Hom_X' _ _ _
  have hG' : G'.map ψ=g' := Matrix.ext fun i j=>MvPolynomial.eval₂Hom_X' _ _ _
  have hH : H.map ψ=h := Matrix.ext fun i j=>MvPolynomial.eval₂Hom_X' _ _ _
  have hH' : H'.map ψ=h' := Matrix.ext fun i j=>MvPolynomial.eval₂Hom_X' _ _ _
  have he := congrArg (fun L => L.map ψ) hh
  rw [Matrix.map_mul,A.natural,A.natural,A.natural,Matrix.map_mul,Matrix.map_mul,hG,hG',hH,hH'] at he
  exact he

theorem Action.right_of_field (A : Action m l d)
    (hf : ∀ (F : Type) [Field F] [CharZero F] (g g' : Mat m F) (h h' : Mat l F),
      A.act g' h' * A.act g h = A.act (g*g') (h*h')) :
    RightCompatible A k := by
  intro g h U V
  rw [A.natural,A.mul_of_field hf]

theorem smul_descend {E : Type} [Field E] (φ : k →+* E) (g h : Mat m k)
    (z w : E) (hz : z ≠ 0) (hw : w ≠ 0) (he : z • g.map φ=w • h.map φ) :
    ∃ t : k, t ≠ 0 ∧ g=t • h := by
  have hh (i j : Fin m) : z*φ (g i j)=w*φ (h i j) := congrFun (congrFun he i) j
  by_cases h0 : ∀ i j,h i j=0
  · refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul]
    ext i j
    apply φ.injective
    apply mul_left_cancel₀ hz
    rw [hh,h0,map_zero,mul_zero,mul_zero]
  push Not at h0
  obtain ⟨i,j,hij⟩ := h0
  let t := g i j / h i j
  have ht : z * φ t = w := by
    rw [show φ t=φ (g i j)/φ (h i j) from map_div₀ _ _ _,←mul_div_assoc,hh,
      mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hij)]
  refine ⟨t,fun h => hw (ht.symm.trans (by rw [h,map_zero,mul_zero])),?_⟩
  ext i j
  apply φ.injective
  apply mul_left_cancel₀ hz
  rw [hh,Matrix.smul_apply,smul_eq_mul,map_mul,←mul_assoc,ht]

theorem projective_bound (A : Action m l d) (u : Entry m l ≃ Fin n)
    (e : Fin r ⊕ Fin 2 ≃ Fin n) (i₀ : Fin m) (j₀ : Fin l) :
    ∃ M : ℕ, ∀ {k E S : Type} [Field k] [Field E] (φ : k→+*E),
      RightCompatible A E →
      ∀ (a b : Fin d→E) (T : Matrix (Fin d) (Fin r) E)
        (J : Fin r→Fin d), (T.submatrix J id).det ≠ 0 →
        HasDirections A b T →
        ∀ (g : S→Mat m k) (h : S→Mat l k),
          (∀ s,∃ z w : E,z≠0 ∧ w≠0 ∧
            (z • (g s).map φ).det=1 ∧ (w • (h s).map φ).det=1 ∧
            A.act (z • (g s).map φ) (w • (h s).map φ) *ᵥ a=b) →
          ∃ L : Finset S, L.card ≤ M ∧ ∀ s, ∃ t ∈ L, ∃ z w : k,
            z≠0 ∧ w≠0 ∧ g s=z • g t ∧ h s=w • h t := by
  obtain ⟨M,hM⟩ := target_bound A u e i₀ j₀
  refine ⟨M,?_⟩
  intro k E S _ _ φ hmul a b T J hT hdir g h hnorm
  choose z w hz hw hg hh hact using hnorm
  obtain ⟨L,hL,hf⟩ := hM hmul a b T J hT hdir
    (fun s=>z s • (g s).map φ) (fun s=>w s • (h s).map φ) hg hh hact
  refine ⟨L,hL,?_⟩
  intro s
  obtain ⟨t,ht,hg',hh'⟩ := hf s
  obtain ⟨u,hu,he⟩ := smul_descend φ _ _ _ _ (hz s) (hz t) hg'
  obtain ⟨v,hv,he'⟩ := smul_descend φ _ _ _ _ (hw s) (hw t) hh'
  exact ⟨t,ht,u,v,hu,hv,he,he'⟩

theorem minor_lift {E : Type} [Field E] (φ : k→+*E) (T : Matrix (Fin d) (Fin r) k)
    (J : Fin r→Fin d) (hT : (T.submatrix J id).det≠0) :
    ((T.map φ).submatrix J id).det≠0 := by
  change (φ.mapMatrix (T.submatrix J id)).det≠0
  rw [←φ.map_det]
  exact (map_ne_zero φ).mpr hT

theorem minor_of_reduction {E : Type} [Field E]
    (π : R→+*k) (φ : R→+*E) (hφ : Function.Injective φ) (T : Matrix (Fin d) (Fin r) R)
    (J : Fin r→Fin d) (hT : ((T.map π).submatrix J id).det≠0) :
    ((T.map φ).submatrix J id).det≠0 := by
  change (π.mapMatrix (T.submatrix J id)).det≠0 at hT
  change (φ.mapMatrix (T.submatrix J id)).det≠0
  rw [←π.map_det] at hT
  rw [←φ.map_det]
  exact fun h => hT (by rw [hφ (h.trans (map_zero φ).symm),map_zero])

theorem paired_det_normalize {q : ℕ} (hbal : 2*m=l*q) (hl : 0<l)
    [IsAlgClosed k] (g : Mat m k) (h : Mat l k)
    (he : g.det*h.det^q=1) (hh : h.det≠0) :
    ∃ t : k,t≠0 ∧ (t⁻¹^2 • g).det=1 ∧ (t • h).det=1 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq h.det⁻¹ hl
  have ht0 : t≠0 := fun hz => inv_ne_zero hh (ht.symm.trans (by rw [hz,zero_pow hl.ne']))
  refine ⟨t,ht0,?_,?_⟩
  · rw [Matrix.det_smul,Fintype.card_fin,←pow_mul,hbal,pow_mul,inv_pow,ht,inv_inv,mul_comm]
    exact he
  · rw [Matrix.det_smul,Fintype.card_fin,ht,inv_mul_cancel₀ hh]

theorem right_cancel_smul (g g' a : Mat m k) (z : k) (ha : a.det ≠ 0)
    (h : g*a = z • (g'*a)) : g=z • g' := by
  have he := congrArg (· * a⁻¹) h
  rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ha.isUnit,
    Matrix.mul_one,Matrix.mul_one] at he
  exact he

theorem dual_sl_fst {s : ℕ} (p : SLChartIndex s → Fin r) (j : Fin r) :
    dualMatrixFst (slChart (Finset.univ (α:=SLChartIndex s)).toList
        (fun i=>if p i=j then (inr (1:k) : TrivSqZeroExt k k) else 0))=1 := by
  let π := (fstHom k k k).toRingHom
  change (slChart _ _).map π=_
  rw [slChart_map]
  have hz (i : SLChartIndex s) :
      π (if p i=j then (inr (1:k) : TrivSqZeroExt k k) else 0)=0 := by
    split <;> rfl
  simp_rw [hz]
  exact slChart_zero _

end NormalizedFiber
end SelmerRank
