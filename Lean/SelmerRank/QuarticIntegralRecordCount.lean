import SelmerRank.QuarticRootFieldUnramified

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix MulOpposite
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev QuarticRecordModel (A B : K) (S T : Finset (FinitePrime K)) :=
  {f : quarticInvariantFiber A B // quarticIntegralRecord S T f.val}

def quarticRecordOrbitSetoid (A B : K) (S T : Finset (FinitePrime K)) :
    Setoid (QuarticRecordModel A B S T) :=
  Setoid.comap (fun f=>f.val.val) (MulAction.orbitRel (globalQuarticIntegralSubgroup K) (BinaryQuartic K))

abbrev QuarticRecordOrbitQuotient (A B : K) (S T : Finset (FinitePrime K)) :=
  Quotient (quarticRecordOrbitSetoid A B S T)

def quarticRecordRationalOrbit {A B : K} {S T : Finset (FinitePrime K)}
    (q : QuarticRecordOrbitQuotient A B S T) :
    QuarticRationalOrbitQuotient A B (quarticIntegralRecord S T) :=
  Quotient.mk _ q.out

theorem quarticRecordRationalOrbit_mem {A B : K} {S T : Finset (FinitePrime K)}
    (q : QuarticRecordOrbitQuotient A B S T) :
    q.out.val.val∈MulAction.orbit (GL (Fin 2) K)ᵐᵒᵖ (quarticRecordRationalOrbit q).out.val.val := by
  have he := Quotient.out_eq (quarticRecordRationalOrbit q)
  change Quotient.mk _ (quarticRecordRationalOrbit q).out=Quotient.mk _ q.out at he
  obtain ⟨g,hg⟩ := Quotient.exact he
  exact ⟨op g,hg⟩

def quarticRecordFiberCode {A B : K} {S T : Finset (FinitePrime K)}
    (q : QuarticRecordOrbitQuotient A B S T) :
    QuarticIntegralOrbitQuotient (quarticRecordRationalOrbit q).out.val.val S T :=
  Quotient.mk _ ⟨q.out.val.val,quarticRecordRationalOrbit_mem q,q.out.property⟩

def quarticRecordOrbitCode {A B : K} {S T : Finset (FinitePrime K)}
    (q : QuarticRecordOrbitQuotient A B S T) :
    Σ r : QuarticRationalOrbitQuotient A B (quarticIntegralRecord S T),
      QuarticIntegralOrbitQuotient r.out.val.val S T :=
  ⟨quarticRecordRationalOrbit q,quarticRecordFiberCode q⟩

theorem quarticRecordOrbitCode_injective {A B : K} {S T : Finset (FinitePrime K)} :
    Function.Injective (quarticRecordOrbitCode (A:=A) (B:=B) (S:=S) (T:=T)) := by
  intro q q' he
  let forget (a : Σ r : QuarticRationalOrbitQuotient A B (quarticIntegralRecord S T),
      QuarticIntegralOrbitQuotient r.out.val.val S T) :
      Quotient (MulAction.orbitRel (globalQuarticIntegralSubgroup K) (BinaryQuartic K)) :=
    Quotient.map Subtype.val (fun _ _ h=>h) a.2
  have hh := congrArg forget he
  change Quotient.mk _ q.out.val.val=Quotient.mk _ q'.out.val.val at hh
  have hrel : q.out.val.val∈MulAction.orbit (globalQuarticIntegralSubgroup K) q'.out.val.val := Quotient.exact hh
  rw [← Quotient.out_eq q,← Quotient.out_eq q']
  exact Quotient.sound hrel

theorem primeSetNorm_nat_cast (S : Finset (FinitePrime K)) :
    ((∏ v∈S,v.asIdeal.absNorm:ℕ):ℝ)=primeSetNorm S := by
  simp [primeSetNorm,primeNorm,Nat.cast_prod]

theorem primeSetNorm_nat_pos (S : Finset (FinitePrime K)) :
    0<(∏ v∈S,v.asIdeal.absNorm:ℕ) := by
  exact Nat.pos_of_ne_zero (fun hz=>by
    have h := primeSetNorm_one_le S
    rw [← primeSetNorm_nat_cast,hz,Nat.cast_zero] at h
    norm_num at h)

theorem quarticRationalRecord_count
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (ε : ℝ) (he : 0<ε) :
    ∃ c : ℝ, 0≤c ∧ ∀ (A B : K) (_hn : (trivialQuartic A B).nonsingular)
      (S T : Finset (FinitePrime K))
      (_hs : ∀ f : QuarticRecordModel A B S T, ∀ v∉S,
        quarticLocalDiscOrder f.val.val v (f.property v).choose=0)
      (Z : ℝ), primeSetNorm S≤Z →
      Finite (QuarticRationalOrbitQuotient A B (quarticIntegralRecord S T)) ∧
        (Nat.card (QuarticRationalOrbitQuotient A B (quarticIntegralRecord S T)):ℝ)≤c*Z^ε := by
  obtain ⟨c,hc,hbound⟩ := quarticRationalOrbit_count (K:=K) C hf ε he
  let D := (NumberField.discr K).natAbs
  have hD : 0<D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  refine ⟨c*(D:ℝ)^ε,by positivity,?_⟩
  intro A B hn S T hs Z hZ
  obtain ⟨hfin,hc'⟩ := hbound A B hn (quarticIntegralRecord S T)
    (D*(∏ v∈S,v.asIdeal.absNorm)) (Nat.mul_pos hD (primeSetNorm_nat_pos S)) (fun f h=>
      quarticTransportAction_supportedDiscriminant_actual f S (fun v=>(h v).choose) (hs ⟨f,h⟩))
  refine ⟨hfin,hc'.trans ?_⟩
  rw [Nat.cast_mul,primeSetNorm_nat_cast,Real.mul_rpow (by positivity) (primeSetNorm_pos S).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (primeSetNorm_pos S).le hZ he.le) (by positivity)

/-- Actual projectively integral binary quartic orbits in a fixed
invariant fiber with a prescribed support and smooth/bad record. -/
theorem quarticIntegralRecord_count
    (C : ℕ→ℕ→ℕ) (hf : FieldCountInput C) (ε : ℝ) (he : 0<ε) :
    ∃ c : ℝ, 0≤c ∧ ∀ (A B : K) (_hn : (trivialQuartic A B).nonsingular)
      (S T : Finset (FinitePrime K))
      (_hs : ∀ f : QuarticRecordModel A B S T, ∀ v∉S,
        quarticLocalDiscOrder f.val.val v (f.property v).choose=0)
      (_htame : ∀ v∈S\T, (6:𝓞 K)∉v.asIdeal)
      (L Z : ℝ), 0≤L →
      (∀ f : QuarticRecordModel A B S T,
        (∏ v∈S∩T, primeNorm v^(quarticLocalDiscOrder f.val.val v (f.property v).choose))≤L) →
      primeSetNorm S≤Z →
      Finite (QuarticRecordOrbitQuotient A B S T) ∧
        (Nat.card (QuarticRecordOrbitQuotient A B S T):ℝ)≤c*L^5*Z^ε := by
  obtain ⟨c₁,hc₁,h₁⟩ := quarticRationalRecord_count (K:=K) C hf (ε/2) (by positivity)
  obtain ⟨c₂,hc₂,h₂⟩ := quarticGlobalOrbit_record_bound (K:=K) (ε/2) (by positivity)
  refine ⟨c₁*c₂,by positivity,?_⟩
  intro A B hn S T hs htame L Z hL0 hL hZ
  let R := QuarticRationalOrbitQuotient A B (quarticIntegralRecord S T)
  let F (r : R) := QuarticIntegralOrbitQuotient r.out.val.val S T
  obtain ⟨hfin,hcard⟩ := h₁ A B hn S T hs Z hZ
  let : Fintype R := Fintype.ofFinite R
  have hh (r : R) : Finite (F r) ∧ (Nat.card (F r):ℝ)≤c₂*L^5*Z^(ε/2) :=
    h₂ r.out.val.val r.out.val.property.2.2 S T (fun v=>(r.out.property v).choose)
      (hs r.out) htame L Z (hL r.out) hZ
  let (r : R) : Fintype (F r) := @Fintype.ofFinite _ (hh r).1
  let encode := quarticRecordOrbitCode (A:=A) (B:=B) (S:=S) (T:=T)
  have hinj := quarticRecordOrbitCode_injective (A:=A) (B:=B) (S:=S) (T:=T)
  refine ⟨Finite.of_injective encode hinj,?_⟩
  have hZ0 : 0<Z := (primeSetNorm_pos S).trans_le hZ
  have hF : 0≤c₂*L^5*Z^(ε/2) := by positivity
  have hq := Nat.card_le_card_of_injective encode hinj
  change Nat.card (QuarticRecordOrbitQuotient A B S T)≤Nat.card (Sigma F) at hq
  rw [Nat.card_eq_fintype_card (α:=Sigma F),Fintype.card_sigma] at hq
  calc
      (Nat.card (QuarticRecordOrbitQuotient A B S T):ℝ) ≤ ∑ r : R,(Fintype.card (F r):ℝ) := by exact_mod_cast hq
      _ ≤ ∑ _ : R,c₂*L^5*Z^(ε/2) := Finset.sum_le_sum (fun r _=>by rw [← Nat.card_eq_fintype_card]; exact (hh r).2)
      _ = (Nat.card R:ℝ)*(c₂*L^5*Z^(ε/2)) := by rw [Nat.card_eq_fintype_card]; simp
      _ ≤ (c₁*Z^(ε/2))*(c₂*L^5*Z^(ε/2)) := mul_le_mul_of_nonneg_right hcard hF
      _ = c₁*c₂*L^5*Z^ε := by
        rw [show c₁*Z^(ε/2)*(c₂*L^5*Z^(ε/2))=c₁*c₂*L^5*(Z^(ε/2)*Z^(ε/2)) by ring,
          ← Real.rpow_add hZ0,show ε/2+ε/2=ε by ring]


end SelmerRank
