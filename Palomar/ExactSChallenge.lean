import Mathlib

open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace SparseFock

noncomputable section

namespace ParsevalFrame

abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def outer {d : ℕ} (x y : EVec d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => x a * y b

structure Frame (n d : ℕ) where
  u : Fin n → EVec d
  parseval : (∑ i, outer (u i) (u i)) = (1 : Matrix (Fin d) (Fin d) ℝ)

def rowMatrix {n d : ℕ} (u : Fin n → EVec d) : Matrix (Fin n) (Fin d) ℝ :=
  fun i a => u i a

end ParsevalFrame

structure FiniteLaw (α : Type*) [Fintype α] where
  weight : α → ℝ
  weight_nonneg : ∀ x, 0 ≤ weight x
  sum_weight : ∑ x, weight x = 1

namespace FiniteLaw

def expect {α : Type*} [Fintype α] (μ : FiniteLaw α) (f : α → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

def indicator {α : Type*} (s : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ s then 1 else 0

def prob {α : Type*} [Fintype α] (μ : FiniteLaw α) (s : Set α) : ℝ :=
  μ.expect (indicator s)

universe u_alpha_ip u_iota_ip

def independentProduct {α : Type u_alpha_ip} {ι : Type u_iota_ip}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  weight x := ∏ i, (μ i).weight (x i)
  weight_nonneg x := Finset.prod_nonneg fun i _ => (μ i).weight_nonneg (x i)
  sum_weight := by
    rw [← Fintype.prod_sum]
    simp only [(μ _).sum_weight, Finset.prod_const_one]

def uniform {α : Type*} [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := 1 / (Fintype.card α : ℝ)
  weight_nonneg _ := by positivity
  sum_weight := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [hcard]

end FiniteLaw

namespace SparseStackModel

inductive Sign where
  | plus
  | minus
  deriving DecidableEq

def Sign.val : Sign → ℝ
  | .plus => 1
  | .minus => -1

def invSqrt (s : ℕ) : ℝ := (Real.sqrt (s : ℝ))⁻¹

end SparseStackModel

namespace SparseStackDistribution

open SparseStackModel

instance : Fintype Sign where
  elems := {.plus, .minus}
  complete x := by cases x <;> simp

end SparseStackDistribution

namespace PaperParameters

noncomputable def cStar : ℝ := (1 - Real.exp (-1))⁻¹

noncomputable def L : ℝ := 90 * cStar ^ 2

noncomputable def failureOrder (d : ℕ) (delta : ℝ) : ℕ :=
  max 1 ⌈Real.logb ((2 : ℕ) : ℝ) ((d : ℝ) / delta)⌉₊

def Dq (d q : ℕ) : ℕ := d + 2 * q + 1

noncomputable def roundedS (q : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈L * ((2 * q + 1 : ℕ) : ℝ) / epsilon⌉₊

noncomputable def M0 (d q : ℕ) (epsilon : ℝ) : ℝ :=
  L ^ 2 * (Dq d q : ℝ) / epsilon ^ 2

noncomputable def roundedB (d q : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈M0 d q epsilon / roundedS q epsilon⌉₊

noncomputable def roundedM (d q : ℕ) (epsilon : ℝ) : ℕ :=
  roundedS q epsilon * roundedB d q epsilon

private theorem cStar_pos : 0 < cStar := by
  exact inv_pos.mpr (by linarith [Real.exp_neg_one_lt_half])

private theorem L_pos : 0 < L := by
  exact mul_pos (by norm_num) (sq_pos_of_pos cStar_pos)

private theorem roundedS_pos {q : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < roundedS q epsilon := by
  have htarget : 0 < L * ((2 * q + 1 : ℕ) : ℝ) / epsilon := by
    exact div_pos (mul_pos L_pos (by positivity)) hepsilon
  have hlower : L * ((2 * q + 1 : ℕ) : ℝ) / epsilon ≤
      (roundedS q epsilon : ℝ) := by
    simpa [roundedS] using
      (Nat.le_ceil (L * ((2 * q + 1 : ℕ) : ℝ) / epsilon))
  exact_mod_cast htarget.trans_le hlower

private theorem M0_pos {d q : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < M0 d q epsilon := by
  have hDq : (0 : ℝ) < (Dq d q : ℕ) := by
    exact_mod_cast (by simp [Dq] : 0 < Dq d q)
  rw [M0]
  exact div_pos (mul_pos (sq_pos_of_pos L_pos) hDq)
    (sq_pos_of_pos hepsilon)

end PaperParameters

namespace MatrixTail

universe u_m u_n

def applyRectMatrix {m : Type u_m} {n : Type u_n} [Fintype m] [Fintype n]
    (K : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  WithLp.toLp (ENNReal.ofNNReal ((2 : ℕ) : NNReal))
    (K.mulVec (WithLp.ofLp x))

end MatrixTail

namespace UniformExactS

open ParsevalFrame SparseStackModel SparseStackDistribution
open PaperParameters

abbrev ExactSupport (m s : ℕ) := Set.powersetCard (Fin m) s

abbrev ExactColumn (m s : ℕ) := ExactSupport m s × (Fin m → Sign)

abbrev ExactSample (m s n : ℕ) := Fin n → ExactColumn m s

def canonicalSupport {m s : ℕ} (hsm : s ≤ m) : ExactSupport m s :=
  Set.powersetCard.ofFinEmb s (Fin m) (Fin.castLEEmb hsm)

def exactSupportNonempty {m s : ℕ} (hsm : s ≤ m) :
    Nonempty (ExactSupport m s) := ⟨canonicalSupport hsm⟩

def exactColumnNonempty {m s : ℕ} (hsm : s ≤ m) :
    Nonempty (ExactColumn m s) :=
  ⟨(canonicalSupport hsm, fun _ => .plus)⟩

def exactColumnLaw {m s : ℕ} (hsm : s ≤ m) : FiniteLaw (ExactColumn m s) := by
  letI : Nonempty (ExactColumn m s) := exactColumnNonempty hsm
  exact FiniteLaw.uniform

def exactSampleLaw {m s n : ℕ} (hsm : s ≤ m) :
    FiniteLaw (ExactSample m s n) :=
  FiniteLaw.independentProduct (fun _ => exactColumnLaw hsm)

def columnValue {m s : ℕ} (x : ExactColumn m s) (r : Fin m) : ℝ := by
  classical
  exact if r ∈ x.1 then (x.2 r).val else 0

/-- Normalized exact-`s` sketch matrix. -/
def sketchMatrix {m s n : ℕ} (X : ExactSample m s n) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun r i => invSqrt s * columnValue (X i) r

/-- Column Gram matrix of the sketch. -/
def sketchGram {m s n : ℕ} (X : ExactSample m s n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (sketchMatrix X).transpose * sketchMatrix X

/-- Embedded Gram matrix `UᵀΠᵀΠU`. -/
def embeddedGram {m s n d : ℕ} (F : Frame n d) (X : ExactSample m s n) :
    Matrix (Fin d) (Fin d) ℝ :=
  (rowMatrix F.u).transpose * (sketchGram X * rowMatrix F.u)

/-- Difference between the embedded Gram matrix and identity. -/
def gramError {m s n d : ℕ} (F : Frame n d) (X : ExactSample m s n) :
    Matrix (Fin d) (Fin d) ℝ := embeddedGram F X - 1

/-- The vector obtained after frame analysis and exact-`s` sketching. -/
def exactSVector {b s n d : ℕ} (F : Frame n d) (X : ExactSample (s * b) s n)
    (x : EVec d) : EuclideanSpace ℝ (Fin (s * b)) :=
  MatrixTail.applyRectMatrix (sketchMatrix X * rowMatrix F.u) x

/-- Literal two-sided squared-norm embedding property. -/
def IsUniformExactSOSE {b s n d : ℕ} (F : Frame n d)
    (X : ExactSample (s * b) s n) (eps : ℝ) : Prop :=
  ∀ x : EVec d,
    (1 - eps) * ‖x‖ ^ 2 ≤ ‖exactSVector F X x‖ ^ 2 ∧
      ‖exactSVector F X x‖ ^ 2 ≤ (1 + eps) * ‖x‖ ^ 2

/-- Multiplying `s` rows by a positive block size leaves room for `s` sites. -/
theorem exactS_le_rows {b s : ℕ} (hb : 0 < b) : s ≤ s * b := by
  nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hb)]

end UniformExactS

namespace MainTheoremAssembly

open PaperParameters

/-- Positivity of the canonical exact-`s` block size. -/
theorem canonicalB_pos {d : ℕ} {delta eps : ℝ}
    (heps0 : 0 < eps) (_heps1 : eps ≤ 1) :
    0 < roundedB d (failureOrder d delta) eps := by
  have hsNat : 0 < roundedS (failureOrder d delta) eps :=
    PaperParameters.roundedS_pos heps0
  have hs : (0 : ℝ) < roundedS (failureOrder d delta) eps := by
    exact_mod_cast hsNat
  have hratio : 0 < M0 d (failureOrder d delta) eps /
      roundedS (failureOrder d delta) eps :=
    div_pos (PaperParameters.M0_pos heps0) hs
  have hlower : M0 d (failureOrder d delta) eps /
      roundedS (failureOrder d delta) eps ≤
      (roundedB d (failureOrder d delta) eps : ℝ) := by
    simpa [roundedB] using
      (Nat.le_ceil (M0 d (failureOrder d delta) eps /
        roundedS (failureOrder d delta) eps))
  exact_mod_cast hratio.trans_le hlower

end MainTheoremAssembly

namespace UniformExactS

open ParsevalFrame PaperParameters

/-- All quantitative conclusions of the canonical independent uniform
signed exact-`s` theorem for one fixed Parseval frame. -/
structure UniformExactSMainConclusions
    {n d : ℕ} (delta eps : ℝ) (F : Frame n d)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) : Prop where
  operatorFailure :
    (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
      {X | eps < ‖gramError F X‖} ≤ delta
  oseSuccess :
    1 - delta ≤
      (exactSampleLaw (n := n)
        (exactS_le_rows (s := roundedS (failureOrder d delta) eps)
          (MainTheoremAssembly.canonicalB_pos
            (d := d) (delta := delta) heps0 heps1))).prob
        {X | IsUniformExactSOSE F X eps}
  exactColumnSparsity :
    ∀ (X : ExactSample
        (roundedS (failureOrder d delta) eps *
          roundedB d (failureOrder d delta) eps)
        (roundedS (failureOrder d delta) eps) n) (i : Fin n),
      Fintype.card
        {r : Fin (roundedS (failureOrder d delta) eps *
          roundedB d (failureOrder d delta) eps) //
          sketchMatrix X r i ≠ 0} =
        roundedS (failureOrder d delta) eps
  qAtLeastOne : 1 ≤ failureOrder d delta
  sparsityStrict :
    (roundedS (failureOrder d delta) eps : ℝ) <
      1356 * (failureOrder d delta : ℝ) / eps
  rowsStrict :
    (roundedM d (failureOrder d delta) eps : ℝ) <
      306456 * ((d : ℝ) + failureOrder d delta) / eps ^ 2
  bAtLeastTwo : 2 ≤ roundedB d (failureOrder d delta) eps
  rowsFactor :
    roundedM d (failureOrder d delta) eps =
      roundedS (failureOrder d delta) eps *
        roundedB d (failureOrder d delta) eps

/-- Independent uniform signed exact-`s` OSNAP upper-edge theorem. -/
theorem uniformExactS_main
    {n d : ℕ} {delta eps : ℝ}
    (hd : 1 ≤ d) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (F : Frame n d) :
    UniformExactSMainConclusions delta eps F heps0 heps1 := by
  sorry

end UniformExactS

end

end SparseFock
