import SelmerRank.QuarticWeilArch
import SelmerRank.QuarticWeilFinite
import SelmerRank.QuarticBodyRatio

/-!
A. Weil, Adeles and Algebraic Groups, notes by M. Demazure and T. Ono,
Institute for Advanced Study, Princeton, 1961, Theorem 3.3.1 on p. 48,
proof completed on p. 55. The split case is specified again in §3.7(a),
pp. 65–66. The original IAS edition is at
https://albert.ias.edu/server/api/core/bitstreams/0e17c904-5f52-415f-9c5b-9b08f05c8c2e/content#page=51
The published reprint is Progress in Mathematics 23 (1982), Ch. III,
https://doi.org/10.1007/978-1-4684-9156-2_3 .

In Theorem 3.3.1 take D=K, n=1, m=2 and ν=1. Thus R=M₂(K),
Γ/Γ₀=Rˣ/Zˣ=PGL₂ and mn/ν=2. The factors for Rˣ/Zˣ are all one
by p. 47. The normalization in §§2.1.1, 2.1.3 and 2.3 uses O_v of
measure one, real length and twice complex area, with multiplier
(√|disc K|)⁻³ in dimension three.

In coordinates g=t·[[a,b],[c,1]] the determinant of the coordinate
change to the four entries is t³. Dividing the invariant GL₂ gauge
by dt/t gives da db dc/(a-bc)². The other finite chart is a column
swap. The finite factor is the product of the two-chart masses of U_v,
since quarticWeilFiniteHaar gives the product subgroup U volume one.
The real and complex factors use the chart outside its null complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace MeasureTheory Set
open scoped Classical NumberField MatrixGroups BigOperators ENNReal Topology

namespace SelmerRank.QuarticPoint
open QuarticPGLChart QuarticArchChart
variable {K : Type} [Field K] [NumberField K]

/-- The Tamagawa measure on the actual finite restricted product times
the archimedean projective group. -/
def quarticWeilTamagawaMeasure (K : Type) [Field K] [NumberField K] :
    Measure (QuarticWeilGroup K) :=
  ENNReal.ofReal ((∏' v : FinitePrime K, quarticWeilLocalMass v) /
    (Real.sqrt |(NumberField.discr K:ℝ)|)^3) •
      (quarticWeilFiniteHaar K).prod (quarticWeilArchGauge K)

/-- Weil, Theorem 3.3.1, split PGL₂ case, in terms of a measurable
system of representatives for the quotient by the rational diagonal. -/
def WeilPGL2Input (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ D : Set (QuarticWeilGroup K), MeasurableSet D → quarticWeilRepresentativeSet D →
    quarticWeilTamagawaMeasure K D = 2

theorem quarticWeilTamagawaMeasure_real (D : Set (QuarticWeilGroup K)) :
    (quarticWeilTamagawaMeasure K).real D =
      (quarticWeilBaseMeasure K).real D * (∏' v : FinitePrime K, (1-(primeNorm v)⁻¹^2)) /
        (ZLattice.covolume (mixedEmbedding.integerLattice K))^3 := by
  have hp : 0 ≤ (∏' v : FinitePrime K, quarticWeilLocalMass v) := by
    rw [quarticWeilLocalMass_product]
    exact (mul_pos (by positivity) quarticLocalPushforwardFactor_product.2).le
  have he : (∏' v : FinitePrime K, quarticWeilLocalMass v) =
      ∏' v : FinitePrime K, (1-(primeNorm v)⁻¹^2) :=
    tprod_congr quarticWeilLocalMass_eq
  rw [Measure.real_def,quarticWeilTamagawaMeasure,quarticWeilBaseMeasure_gauge,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (div_nonneg hp (pow_nonneg (Real.sqrt_nonneg _) _)),
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofNat,he,
    NumberField.mixedEmbedding.covolume_integerLattice,Measure.real_def]
  simp only [div_eq_mul_inv,inv_pow,_root_.mul_inv_rev,inv_inv,mul_pow]
  ring

theorem quarticWeilDomain_ratio (hW : WeilPGL2Input K)
    (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) :
    quarticBodyRatio F = 2 := by
  obtain ⟨D,hm,hd,hμ⟩ := quarticWeilDomain_of_fundamental F hF
  have hT := congrArg ENNReal.toReal (hW D hm hd)
  rw [←Measure.real_def,quarticWeilTamagawaMeasure_real,ENNReal.toReal_ofNat] at hT
  have hf : quarticWeilBaseMeasure K D ≠ ⊤ := by
    intro he
    rw [Measure.real_def,he,ENNReal.toReal_top,zero_mul,zero_div] at hT
    norm_num at hT
  rw [hμ] at hf
  have hq (q : QuarticAdelicClass K) : quarticWeilArchMixed K (F q) ≠ ⊤ :=
    ((ENNReal.le_tsum q).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  rw [Measure.real_def,hμ,ENNReal.tsum_toReal_eq hq] at hT
  rw [quarticBodyRatio_chart]
  exact hT

theorem quarticBodyPairScale_tamagawa (hW : WeilPGL2Input K)
    (F : QuarticAdelicClass K → Set (QuarticArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (quarticBetaArchGroup q) (F q) (quarticArchHaarMeasure K)) :
    ((quarticArchHaarMeasure K).real (quarticArchSmallWindow K))⁻¹ *
      (∑' q, (quarticArchHaarMeasure K).real (F q)) * quarticBodyPairScale K = 2 := by
  rw [mul_assoc]
  exact quarticWeilDomain_ratio hW F hF

theorem quarticBodyCanonicalRatio_tamagawa (hW : WeilPGL2Input K) :
    quarticBodyCanonicalRatio K = 2 := by
  choose F _ hF using quarticBetaArchGroup_fundamentalDomain (K:=K)
  rw [←quarticBodyRatio_canonical F hF]
  exact quarticWeilDomain_ratio hW F hF

end SelmerRank.QuarticPoint
