import Mathlib

/-!
# Limited-independence SparseStack challenge

This file states the limited-independence upper-tail theorem for the rounded
SparseStack parameters.  It deliberately imports only Mathlib and spells out
the finite probability law, the sketch, and the marginal-matching hypothesis.

The primitive coordinate at `(g,i)` is the **combined** selector
`(h_g(i), sigma_(g,i)) : Fin b x Sign`.  Thus `MatchesUpTo mu nu (4*q)` below
means exact agreement of every marginal involving at most `4*q` combined
hash-sign coordinates.  It does **not** assert the sharper, different premise
of separately `4*q`-wise signs and `2*q`-wise hashes.
-/

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace SparseFock

noncomputable section

namespace ParsevalFrame

/-- Real Euclidean `d`-space. -/
abbrev EVec (d : Nat) := EuclideanSpace Real (Fin d)

/-- The rank-one matrix `x y^T`. -/
def outer {d : Nat} (x y : EVec d) : Matrix (Fin d) (Fin d) Real :=
  fun a b => x a * y b

/-- A finite Parseval frame, encoded by `sum_i u_i u_i^T = I`. -/
structure Frame (n d : Nat) where
  u : Fin n -> EVec d
  parseval : (∑ i, outer (u i) (u i)) = (1 : Matrix (Fin d) (Fin d) Real)

/-- The matrix whose row `i` is the frame vector `u i`. -/
def rowMatrix {n d : Nat} (u : Fin n -> EVec d) : Matrix (Fin n) (Fin d) Real :=
  fun i a => u i a

end ParsevalFrame

/-- A probability law on a finite type, represented by explicit real weights. -/
structure FiniteLaw (alpha : Type*) [Fintype alpha] where
  weight : alpha -> Real
  weight_nonneg : forall x, 0 <= weight x
  sum_weight : ∑ x, weight x = 1

namespace FiniteLaw

/-- Expectation under an explicit finite law. -/
def expect {α : Type*} [Fintype α] (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

/-- The real-valued indicator of a set. -/
def indicator {α : Type*} (s : Set α) (x : α) : ℝ :=
  by
    classical
    exact if x ∈ s then 1 else 0

/-- Probability of an event. -/
def prob {α : Type*} [Fintype α] (μ : FiniteLaw α) (s : Set α) : ℝ :=
  μ.expect (indicator s)

universe u_alpha_ip u_iota_ip

/-- Product law with mutually independent coordinates. -/
def independentProduct {α : Type u_alpha_ip} {ι : Type u_iota_ip}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  weight_nonneg x := Finset.prod_nonneg fun i _hi => (μ i).weight_nonneg (x i)
  sum_weight := by
    rw [← Fintype.prod_sum]
    simp only [(μ _).sum_weight, Finset.prod_const_one]

end FiniteLaw

namespace SparseStackModel

open ParsevalFrame

/-- A Rademacher sign. -/
inductive Sign where
  | plus
  | minus
  deriving DecidableEq

/-- The real value of a Rademacher sign. -/
def Sign.val : Sign -> Real
  | .plus => 1
  | .minus => -1

/-- A deterministic SparseStack outcome. -/
structure Sample (s b n : Nat) where
  h : Fin s × Fin n -> Fin b
  sign : Fin s × Fin n -> Sign

/-- Hash location of column `i` in block `g`. -/
def Sample.hash {s b n : Nat} (Z : Sample s b n) (g : Fin s) (i : Fin n) : Fin b :=
  Z.h (g, i)

/-- Sign of column `i` in block `g`. -/
def Sample.sgn {s b n : Nat} (Z : Sample s b n) (g : Fin s) (i : Fin n) : Sign :=
  Z.sign (g, i)

/-- The signed coordinate vector selected by one primitive outcome. -/
def signedBasis {s b n : Nat} (Z : Sample s b n) (g : Fin s) (i : Fin n) :
    EVec b :=
  WithLp.toLp 2 fun a => if a = Z.hash g i then (Z.sgn g i).val else 0

/-- The normalization `s^(-1/2)`. -/
def invSqrt (s : Nat) : Real := (Real.sqrt (s : Real))⁻¹

/-- The normalized stacked sketch matrix. -/
def stackMatrix {s b n : Nat} (Z : Sample s b n) :
    Matrix (Fin s × Fin b) (Fin n) Real :=
  fun r i => invSqrt s * signedBasis Z r.1 i r.2

/-- The sketch Gram matrix `Pi^T Pi`. -/
def sketchGram {s b n : Nat} (Z : Sample s b n) : Matrix (Fin n) (Fin n) Real :=
  (stackMatrix Z).transpose * stackMatrix Z

/-- The embedded Gram matrix `U^T Pi^T Pi U`. -/
def embeddedGram {s b n d : Nat} (F : Frame n d) (Z : Sample s b n) :
    Matrix (Fin d) (Fin d) Real :=
  (ParsevalFrame.rowMatrix F.u).transpose *
    (sketchGram Z * ParsevalFrame.rowMatrix F.u)

/-- The embedded Gram error `U^T Pi^T Pi U - I`. -/
def gramError {s b n d : Nat} (F : Frame n d) (Z : Sample s b n) :
    Matrix (Fin d) (Fin d) Real :=
  embeddedGram F Z - 1

end SparseStackModel

namespace SparseStackDistribution

open SparseStackModel

instance : Fintype Sign where
  elems := {.plus, .minus}
  complete x := by cases x <;> simp

/-- There are exactly two Rademacher signs. -/
@[simp] theorem card_sign : Fintype.card Sign = 2 := by decide

/-- One combined hash-sign selector. -/
abbrev SignedHash (b : Nat) := Fin b × Sign

/-- Uniform row and independent uniform sign for one combined selector. -/
def selectorLaw (b : Nat) (hb : 0 < b) : FiniteLaw (SignedHash b) where
  weight := fun _ => 1 / (((2 : Nat) : Real) * (b : Real))
  weight_nonneg := by
    intro _
    exact div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg b))
  sum_weight := by
    simp [Fintype.card_prod]
    have hb0 : (b : Real) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
    field_simp

/-- The array of all combined selectors `(h_g(i), sigma_(g,i))`. -/
abbrev RawSample (s b n : Nat) := (Fin s × Fin n) -> SignedHash b

/-- The fully independent product law on combined selectors. -/
def rawSampleLaw (s b n : Nat) (hb : 0 < b) : FiniteLaw (RawSample s b n) :=
  FiniteLaw.independentProduct (fun _ : Fin s × Fin n => selectorLaw b hb)

/-- Convert paired selectors into the deterministic sketch sample. -/
def toSample {s b n : Nat} (z : RawSample s b n) : Sample s b n where
  h := fun p => (z p).1
  sign := fun p => (z p).2

end SparseStackDistribution

namespace FiniteLocalMoments

/-- `f` depends only on the named coordinate set `S`. -/
def DependsOn {iota alpha : Type*} [DecidableEq iota]
    (S : Finset iota) (f : (iota -> alpha) -> Real) : Prop :=
  forall x y, (forall i, i ∈ S -> x i = y i) -> f x = f y

/-- Exact equality of all combined-coordinate marginals through order `k`.
Equivalently, every real observable depending on at most `k` coordinates has
the same expectation under the two finite laws. -/
def MatchesUpTo {iota alpha : Type*}
    [Fintype iota] [DecidableEq iota] [Fintype alpha]
    (mu nu : FiniteLaw (iota -> alpha)) (k : Nat) : Prop :=
  forall (S : Finset iota), S.card <= k ->
    forall f : (iota -> alpha) -> Real,
      DependsOn S f -> mu.expect f = nu.expect f

end FiniteLocalMoments

namespace PaperParameters

/-- The convex-order constant `(1-exp(-1))^(-1)`. -/
noncomputable def cStar : Real := (1 - Real.exp (-1))⁻¹

/-- The global rounding constant `90*cStar^2`. -/
noncomputable def L : Real := 90 * cStar ^ 2

/-- The base-two failure order `max(1, ceil(log_2(d/delta)))`. -/
noncomputable def failureOrder (d : Nat) (delta : Real) : Nat :=
  max 1 ⌈Real.logb ((2 : Nat) : Real) ((d : Real) / delta)⌉₊

/-- The augmented dimension `d+2q+1`. -/
def Dq (d q : Nat) : Nat := d + 2 * q + 1

/-- Rounded column sparsity. -/
noncomputable def roundedS (q : Nat) (epsilon : Real) : Nat :=
  ⌈L * ((2 * q + 1 : Nat) : Real) / epsilon⌉₊

/-- The unrounded row target. -/
noncomputable def M0 (d q : Nat) (epsilon : Real) : Real :=
  L ^ 2 * (Dq d q : Real) / epsilon ^ 2

/-- Rounded number of rows per stack. -/
noncomputable def roundedB (d q : Nat) (epsilon : Real) : Nat :=
  ⌈M0 d q epsilon / roundedS q epsilon⌉₊

end PaperParameters

namespace MainTheoremAssembly

open PaperParameters

/-- Positivity certificate for the canonical rounded block size. -/
theorem canonicalB_pos {d : Nat} {delta eps : Real}
    (heps0 : 0 < eps) (_heps1 : eps <= 1) :
    0 < roundedB d (failureOrder d delta) eps := by
  have hgap : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_neg_one_lt_half]
  have hc : 0 < cStar := by
    exact inv_pos.mpr hgap
  have hL : 0 < L := by
    exact mul_pos (by norm_num) (sq_pos_of_pos hc)
  have hsTarget :
      0 < L * ((2 * failureOrder d delta + 1 : Nat) : Real) / eps := by
    exact div_pos (mul_pos hL (by positivity)) heps0
  have hsLower :
      L * ((2 * failureOrder d delta + 1 : Nat) : Real) / eps <=
        (roundedS (failureOrder d delta) eps : Real) := by
    simpa [roundedS] using Nat.le_ceil
      (L * ((2 * failureOrder d delta + 1 : Nat) : Real) / eps)
  have hs : (0 : Real) < roundedS (failureOrder d delta) eps :=
    hsTarget.trans_le hsLower
  have hDq : (0 : Real) < Dq d (failureOrder d delta) := by
    exact_mod_cast (show 0 < Dq d (failureOrder d delta) by simp [Dq])
  have hm : 0 < M0 d (failureOrder d delta) eps := by
    exact div_pos (mul_pos (sq_pos_of_pos hL) hDq) (sq_pos_of_pos heps0)
  have hratio :
      0 < M0 d (failureOrder d delta) eps /
        (roundedS (failureOrder d delta) eps : Real) := div_pos hm hs
  have hbLower :
      M0 d (failureOrder d delta) eps /
          (roundedS (failureOrder d delta) eps : Real) <=
        (roundedB d (failureOrder d delta) eps : Real) := by
    simpa [roundedB] using Nat.le_ceil
      (M0 d (failureOrder d delta) eps /
        (roundedS (failureOrder d delta) eps : Real))
  exact_mod_cast hratio.trans_le hbLower

end MainTheoremAssembly

namespace SparseStackLimitedIndependence

open ParsevalFrame SparseStackModel SparseStackDistribution
open FiniteLocalMoments PaperParameters MainTheoremAssembly

/--
At the rounded SparseStack parameters, exact `4q`-coordinate marginal
agreement of the **combined** selectors `(hash, sign)`, where
`q = failureOrder d delta`, bounds the fixed-frame Gram-error failure
probability by `delta`.

This statement does not claim that separate `4q`-wise sign independence and
`2q`-wise hash independence are sufficient.
-/
theorem rounded_operator_norm_failure_le_delta
    {n d : Nat} {delta eps : Real}
    (hd : 1 <= d) (hdelta0 : 0 < delta) (hdelta1 : delta <= 1)
    (heps0 : 0 < eps) (heps1 : eps <= 1) (F : Frame n d)
    (mu : FiniteLaw
      (RawSample (roundedS (failureOrder d delta) eps)
        (roundedB d (failureOrder d delta) eps) n))
    (hmatch : MatchesUpTo mu
      (rawSampleLaw (roundedS (failureOrder d delta) eps)
        (roundedB d (failureOrder d delta) eps) n
        (canonicalB_pos (d := d) (delta := delta) heps0 heps1))
      (4 * failureOrder d delta)) :
    mu.prob {z | eps < ‖gramError F (toSample z)‖} <= delta := by
  sorry

end SparseStackLimitedIndependence

end

end SparseFock
