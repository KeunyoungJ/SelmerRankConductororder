import SelmerRank.QuarticArchResidueDiscrepancy

/-! Uniform projected discrepancy on all finite-index residue lattices
inside a fixed real lattice. The box uses the actual compact core radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField MeasureTheory Module Set
open scoped Classical NumberField Topology ENNReal
namespace SelmerRank.HigherRecord
variable {ι : Type} [Fintype ι] {d e n : ℕ}

def κ (e n : ℕ) := (1:ℝ)/(2*e*n)
def boxExponent (e n : ℕ) (ε : ℝ) := (1+5*ε)/((e:ℝ)*n)

theorem proper (he : 0 < e) (hn : 0 < n) (hde : 6*d = 5*e)
    (ε : ℝ) (hε : 0 ≤ ε) (hs : 5*d*ε ≤ 1/(2*(n:ℝ)))
    (k : ℕ) (hk : k < d*n) :
    boxExponent e n ε * k ≤ 5/6-κ e n := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hde' : 6*(d:ℝ) = 5*e := by exact_mod_cast hde
  have hk' : (k:ℝ)+1 ≤ (d:ℝ)*n := by exact_mod_cast hk
  have h := (le_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp hs
  rw [boxExponent,κ,div_mul_eq_mul_div,show (1:ℝ)/(2*e*n) = (1/2)/(e*n) by ring,
    le_sub_iff_add_le,←add_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hk' hε,congrArg (fun z : ℝ => z*n) hde']

theorem separation (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ L, x ≠ 0 → r ≤ euclideanCoordinateNorm x := by
  have ho : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_singleton_iff.mp ho
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro x hx hx0
  let y : L := ⟨x,hx⟩
  have hn : ε ≤ ‖x‖ := by
    by_contra! hn
    apply hx0
    exact congrArg Subtype.val (h y (by simpa [dist_zero_right] using hn))
  exact (min_le_left ε 1).trans (hn.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 x))).mpr
    (fun i => by simpa only [Real.norm_eq_abs,euclideanCoordinateNorm] using euclideanCoordinateNorm_ge x i)))

theorem widths (hι : Fintype.card ι = d*n) (he : 0 < e) (hn : 0 < n) (hde : 6*d = 5*e)
    (R Z r ε : ℝ) (hR : 1 ≤ R) (hZ : 1 ≤ Z) (hr : 0 < r) (hr' : r ≤ 1)
    (hε : 0 ≤ ε) (hs : 5*d*ε ≤ 1/(2*(n:ℝ))) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ),
      (∏ _i ∈ S, 2*(R*Z^(boxExponent e n ε)))/r^S.card) ≤
      (2:ℝ)^(Fintype.card ι)*((2*R/r)^(Fintype.card ι)*Z^(5/6-κ e n)) := by
  let B := (2*R/r)^(Fintype.card ι)*Z^(5/6-κ e n)
  let S := (Finset.univ : Finset ι).powerset.filter (fun S => S ≠ Finset.univ)
  change ∑ T ∈ S, _ ≤ _
  calc
    _ ≤ ∑ _T ∈ S, B := by
      apply Finset.sum_le_sum
      intro T hT
      have hc : T.card < Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _,(Finset.mem_filter.mp hT).2⟩)
      rw [Finset.prod_const,←div_pow,show 2*(R*Z^(boxExponent e n ε))/r=
        2*R/r*Z^(boxExponent e n ε) by ring,mul_pow,←Real.rpow_mul_natCast (by linarith : 0 ≤ Z)]
      refine mul_le_mul (pow_le_pow_right₀ ?_ hc.le)
        (Real.rpow_le_rpow_of_exponent_le hZ (proper he hn hde ε hε hs _ (hc.trans_eq hι)))
        (Real.rpow_nonneg (by linarith) _) (by positivity)
      exact (le_div_iff₀ hr).mpr (by linarith)
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
      have h := Finset.card_le_card (Finset.filter_subset (fun S : Finset ι => S ≠ Finset.univ)
        (Finset.univ : Finset ι).powerset)
      rw [Finset.card_powerset,Finset.card_univ] at h
      exact_mod_cast h

theorem projected_error (hι : Fintype.card ι = d*n) (he : 0 < e) (hn : 0 < n) (hde : 6*d = 5*e)
    (M : Submodule ℤ (ι → ℝ)) [DiscreteTopology M] (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Submodule ℤ (ι → ℝ))
      [DiscreteTopology L] [IsZLattice ℝ L], L ≤ M →
      ∀ (U : Set (ι → ℝ)) (u : ι → ℝ) (Z ε : ℝ), 1 ≤ Z → 0 ≤ ε → 5*d*ε ≤ 1/(2*(n:ℝ)) →
        (∀ x ∈ U, ∀ i, |x i + u i| ≤ R * Z^(boxExponent e n ε)) →
          projectedLatticeError L U ≤ C*Z^(5/6-κ e n) := by
  obtain ⟨r,hr,hr',hsep⟩ := separation M
  refine ⟨(2:ℝ)^(Fintype.card ι)*(2*R/r)^(Fintype.card ι),by positivity,?_⟩
  intro L _ _ hL U u Z ε hZ hε hs hbox
  let a := R * Z^(boxExponent e n ε)
  let l := fun i => -u i-a
  let b := fun i => -u i+a
  have hu : ∀ i, l i ≤ b i := by
    have ha : 0 ≤ a := by unfold a; positivity
    intro i
    dsimp [l,b]
    linarith
  have hx (x) (hx : x ∈ U) (i) : l i ≤ x i ∧ x i ≤ b i := by
    have hi : |x i + u i| ≤ a := hbox x hx i
    rw [abs_le] at hi
    dsimp [l,b]
    constructor <;> linarith
  apply (projectedLatticeError_le_box L U l b hx hu hr (fun x hx => hsep x (hL hx))).trans
  have h (i) : b i-l i = 2*(R * Z^(boxExponent e n ε)) := by dsimp [l,b,a]; ring
  simp only [h]
  rw [mul_assoc ((2:ℝ)^(Fintype.card ι))]
  exact widths hι he hn hde R Z r ε hR hZ hr hr' hε hs

theorem residue_count {A : Type} [AddCommGroup A] (L : Submodule ℤ (ι → ℝ))
    (ψ : L →+ A) (u : L) (U : Set (ι → ℝ)) :
    Nat.card {x : L // ψ x = ψ u ∧ x.val ∈ U} =
      Nat.card {x : ι → ℝ // x ∈ residueKernelLattice L ψ ∧ x+u.val ∈ U} := by
  let f : {x : L // ψ x = ψ u ∧ x.val ∈ U} →
      {x : ι → ℝ // x ∈ residueKernelLattice L ψ ∧ x+u.val ∈ U} :=
    fun x => ⟨x.val.val-u.val,(residueKernelLattice_sub_mem _ _ _ _).mpr x.property.1,
      by rw [sub_add_cancel]; exact x.property.2⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · exact fun _ _ h => Subtype.ext (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
  · intro y
    let x : L := ⟨y.val+u.val,L.add_mem (residueKernelLattice_le L ψ y.property.1) u.property⟩
    refine ⟨⟨x,(residueKernelLattice_sub_mem L ψ x u).mp ?_,y.property.2⟩,Subtype.ext ?_⟩
    · change y.val+u.val-u.val ∈ _
      rw [add_sub_cancel_right]
      exact y.property.1
    · exact add_sub_cancel_right _ _

theorem residue_discrepancy [Nonempty ι] (hBW : BarroeroWidmerProjectionInput)
    (hι : Fintype.card ι = d*n) (he : 0 < e) (hn : 0 < n) (hde : 6*d = 5*e)
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (R : ℝ) (hR : 1 ≤ R)
    {P W : Type} [AddCommGroup P] [Module ℝ P] [FiniteDimensional ℝ P]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (P × (ι → ℝ)) × W → Prop) (hF : RealExpRegion _ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [AddCommGroup A] [Finite A]
      (ψ : L →+ A), Function.Surjective ψ → ∀ (r : A) (p : P) (Z ε : ℝ), 1 ≤ Z →
      0 ≤ ε → 5*d*ε ≤ 1/(2*(n:ℝ)) →
      (∀ x, (∃ w, F ((p,x),w)) → ∀ i, |x i| ≤ R * Z^(boxExponent e n ε)) →
      let U := {x | ∃ w, F ((p,x),w)}
      |(Nat.card {x : L // ψ x = r ∧ x.val ∈ U}:ℝ) -
        volume.real U / ZLattice.covolume L * (Nat.card A:ℝ)⁻¹| ≤ C * Z^(5/6-κ e n) := by
  obtain ⟨B,hB,hb⟩ := hBW.translated F hF
  obtain ⟨D,hD,hd⟩ := projected_error hι he hn hde L R hR
  refine ⟨B*D,mul_nonneg hB hD,?_⟩
  intro A _ _ ψ hψ r p Z ε hZ hε hs hbox U
  obtain ⟨u,rfl⟩ := hψ r
  have hc : ZLattice.covolume (residueKernelLattice L ψ) = (Nat.card A:ℝ)*ZLattice.covolume L := by
    rw [←residueKernelLattice_relIndex L ψ hψ]
    exact (div_eq_iff (ZLattice.covolume_ne_zero L)).mp
      (ZLattice.covolume_div_covolume_eq_relIndex _ _ (residueKernelLattice_le L ψ))
  have hv : volume.real {x | ∃ w, F ((p,x+u.val),w)} = volume.real U := by
    change volume.real ((fun x => x+u.val) ⁻¹' U) = _
    rw [Measure.real_def,Measure.real_def,measure_preimage_add_right]
  have ht := (hb p u.val _ (residueKernelLattice L ψ) hbox).trans
    (mul_le_mul_of_nonneg_left (hd _ (residueKernelLattice_le L ψ) _ u.val
      Z ε hZ hε hs (fun x hx => hbox (x+u.val) hx)) hB)
  rw [latticeDiscrepancy,hv,hc] at ht
  rw [residue_count,show volume.real U / ZLattice.covolume L volume * (Nat.card A:ℝ)⁻¹ =
    volume.real U / ((Nat.card A:ℝ)*ZLattice.covolume L volume) by ring,mul_assoc B D]
  exact ht

end SelmerRank.HigherRecord
