import SparseFockFormal.UniformExactSSymmetry
import Mathlib.Tactic

/-!
# Conditional law and barycenter of the uniform exact-s coupling

This file disintegrates the explicit fill/thin joint law over its uniform
exact-column marginal.  Signed-row symmetry and the exact overlap identity
then identify the conditional iid barycenter.
-/

open scoped BigOperators

namespace SparseFock.UniformExactS

open SparseIIDCoupling SparseStackModel

noncomputable section

/-! ## Exact disintegration -/

theorem exactColumnWeight_pos {b s : ℕ} (hb : 0 < b)
    (x : ExactColumn (s * b) s) :
    0 < (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x := by
  classical
  letI : Nonempty (ExactColumn (s * b) s) :=
    exactColumnNonempty (exactS_le_rows (s := s) hb)
  rw [exactColumnLaw]
  change 0 < 1 / (Fintype.card (ExactColumn (s * b) s) : ℝ)
  positivity

/-- The literal conditional law `Y | X=x`. -/
def conditionalYLaw {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) : FiniteLaw (NestedY b s) where
  weight y := (jointColumnLaw hb hs).weight (y, x) /
    (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x
  weight_nonneg y := div_nonneg
    ((jointColumnLaw hb hs).weight_nonneg (y, x))
    (exactColumnWeight_pos hb x).le
  sum_weight := by
    rw [← Finset.sum_div]
    change xMarginal hb hs x /
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x = 1
    rw [xMarginal_eq_exactColumnWeight hb hs x]
    exact div_self (ne_of_gt (exactColumnWeight_pos hb x))

@[simp] theorem conditionalYLaw_weight {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (x : ExactColumn (s * b) s)
    (y : NestedY b s) :
    (conditionalYLaw hb hs x).weight y =
      (jointColumnLaw hb hs).weight (y, x) /
        (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x := rfl

/-- Bayes identity for one exact-s column. -/
theorem jointColumn_disintegrates {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (y : NestedY b s) (x : ExactColumn (s * b) s) :
    (jointColumnLaw hb hs).weight (y, x) =
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
        (conditionalYLaw hb hs x).weight y := by
  rw [conditionalYLaw_weight]
  field_simp [ne_of_gt (exactColumnWeight_pos hb x)]

/-- Mixing the conditional laws against the exact-column law recovers the iid
ternary law exactly. -/
theorem conditionalYLaw_mixture {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (y : NestedY b s) :
    (∑ x, (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
      (conditionalYLaw hb hs x).weight y) =
      (nestedYLaw hb s).weight y := by
  simp_rw [← jointColumn_disintegrates hb hs y]
  exact jointColumn_y_marginal hb hs y

/-! ## Support-size observables are independent of the exact column -/

/-- Unnormalized joint fiber expectation of an observable depending only on
the iid support size. -/
def supportFiberMoment {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (phi : ℕ → ℝ) (x : ExactColumn (s * b) s) : ℝ :=
  ∑ y, (jointColumnLaw hb hs).weight (y, x) * phi (totalSupport y)

theorem supportFiberMoment_transform {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (phi : ℕ → ℝ)
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (x : ExactColumn (s * b) s) :
    supportFiberMoment hb hs phi (transformColumn pi eps x) =
      supportFiberMoment hb hs phi x := by
  calc
    supportFiberMoment hb hs phi (transformColumn pi eps x) =
        ∑ y, (jointColumnLaw hb hs).weight
          (y, transformColumn pi eps x) * phi (totalSupport y) := rfl
    _ = ∑ y, (jointColumnLaw hb hs).weight
          (transformY pi eps y, transformColumn pi eps x) *
            phi (totalSupport (transformY pi eps y)) := by
      exact ((transformYEquiv pi eps).sum_comp
        (fun y => (jointColumnLaw hb hs).weight
          (y, transformColumn pi eps x) * phi (totalSupport y))).symm
    _ = ∑ y, (jointColumnLaw hb hs).weight (y, x) *
          phi (totalSupport y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [jointColumnLaw_weight_transform hb hs, totalSupport_transformY]
    _ = supportFiberMoment hb hs phi x := rfl

theorem supportFiberMoment_constant {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (phi : ℕ → ℝ)
    (x z : ExactColumn (s * b) s) :
    supportFiberMoment hb hs phi x = supportFiberMoment hb hs phi z := by
  obtain ⟨pi, eps, h⟩ := exists_transformColumn_eq x z
  rw [← h, supportFiberMoment_transform]

theorem sum_supportFiberMoment {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (phi : ℕ → ℝ) :
    (∑ x, supportFiberMoment hb hs phi x) =
      (nestedYLaw hb s).expect (fun y => phi (totalSupport y)) := by
  rw [FiniteLaw.expect]
  calc
    (∑ x, supportFiberMoment hb hs phi x) =
        ∑ y, ∑ x, (jointColumnLaw hb hs).weight (y, x) *
          phi (totalSupport y) := by
      simp only [supportFiberMoment]
      rw [Finset.sum_comm]
    _ = ∑ y, (nestedYLaw hb s).weight y * phi (totalSupport y) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, jointColumn_y_marginal]

theorem supportFiberMoment_eq_weight_mul_expect {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (phi : ℕ → ℝ)
    (x : ExactColumn (s * b) s) :
    supportFiberMoment hb hs phi x =
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
        (nestedYLaw hb s).expect (fun y => phi (totalSupport y)) := by
  classical
  letI : Nonempty (ExactColumn (s * b) s) :=
    exactColumnNonempty (exactS_le_rows (s := s) hb)
  let N : ℝ := Fintype.card (ExactColumn (s * b) s)
  have hconst : ∀ z : ExactColumn (s * b) s,
      supportFiberMoment hb hs phi z = supportFiberMoment hb hs phi x :=
    fun z => supportFiberMoment_constant hb hs phi z x
  have hN : N * supportFiberMoment hb hs phi x =
      (nestedYLaw hb s).expect (fun y => phi (totalSupport y)) := by
    calc
      N * supportFiberMoment hb hs phi x =
          ∑ _z : ExactColumn (s * b) s,
            supportFiberMoment hb hs phi x := by simp [N]
      _ = ∑ z : ExactColumn (s * b) s,
          supportFiberMoment hb hs phi z := by
        apply Finset.sum_congr rfl
        intro z _
        exact (hconst z).symm
      _ = _ := sum_supportFiberMoment hb hs phi
  rw [exactColumnLaw]
  change supportFiberMoment hb hs phi x =
    (1 / N) * (nestedYLaw hb s).expect (fun y => phi (totalSupport y))
  have hN0 : N ≠ 0 := by
    dsimp [N]
    positivity
  calc
    supportFiberMoment hb hs phi x =
        (nestedYLaw hb s).expect (fun y => phi (totalSupport y)) / N := by
      apply (eq_div_iff hN0).2
      simpa [mul_comm] using hN
    _ = (1 / N) *
        (nestedYLaw hb s).expect (fun y => phi (totalSupport y)) := by
      field_simp [hN0]

theorem conditional_expect_supportFunction {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (phi : ℕ → ℝ)
    (x : ExactColumn (s * b) s) :
    (conditionalYLaw hb hs x).expect (fun y => phi (totalSupport y)) =
      (nestedYLaw hb s).expect (fun y => phi (totalSupport y)) := by
  rw [FiniteLaw.expect]
  simp only [conditionalYLaw_weight]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  change supportFiberMoment hb hs phi x /
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x = _
  rw [supportFiberMoment_eq_weight_mul_expect hb hs]
  field_simp [ne_of_gt (exactColumnWeight_pos hb x)]

theorem conditional_expect_minSupport {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) :
    (conditionalYLaw hb hs x).expect
      (fun y => (min (totalSupport y) s : ℝ)) =
      (s : ℝ) * couplingA (s := s) hb := by
  calc
    (conditionalYLaw hb hs x).expect
        (fun y => (min (totalSupport y) s : ℝ)) =
        (nestedYLaw hb s).expect
          (fun y => (min (totalSupport y) s : ℝ)) := by
      exact conditional_expect_supportFunction hb hs
        (fun k => (min k s : ℝ)) x
    _ = (s : ℝ) * couplingA (s := s) hb := by
      rw [couplingA]
      have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
      field_simp [hsR]

/-! ## Coordinate moments -/

/-- Columns with the same support and the same signs on that support are
indistinguishable to the fill/thin compatibility relation. -/
theorem compatible_congr_column {b s : ℕ} (y : NestedY b s)
    (x z : ExactColumn (s * b) s)
    (hsupport : (x.1 : Finset (Fin (s * b))) =
      (z.1 : Finset (Fin (s * b))))
    (hsign : ∀ r ∈ (x.1 : Finset (Fin (s * b))), x.2 r = z.2 r) :
    Compatible y x ↔ Compatible y z := by
  classical
  unfold Compatible
  split_ifs with hlarge
  · constructor
    · rintro ⟨hsub, hmatch⟩
      constructor
      · simpa [← hsupport] using hsub
      · intro r hr
        have hrx : r ∈ (x.1 : Finset (Fin (s * b))) := by
          simpa [hsupport] using hr
        simpa [← hsign r hrx] using hmatch r hrx
    · rintro ⟨hsub, hmatch⟩
      constructor
      · simpa [hsupport] using hsub
      · intro r hr
        have hrz : r ∈ (z.1 : Finset (Fin (s * b))) := by
          simpa [← hsupport] using hr
        simpa [hsign r hr] using hmatch r hrz
  · constructor
    · rintro ⟨hsub, hmatch⟩
      constructor
      · simpa [← hsupport] using hsub
      · intro r hr
        have hrx := hsub hr
        simpa [← hsign r hrx] using hmatch r hr
    · rintro ⟨hsub, hmatch⟩
      constructor
      · simpa [hsupport] using hsub
      · intro r hr
        have hrx : r ∈ (x.1 : Finset (Fin (s * b))) := by
          have : r ∈ (z.1 : Finset (Fin (s * b))) := hsub hr
          simpa [← hsupport] using this
        simpa [hsign r hrx] using hmatch r hr

theorem selectionKernel_weight_congr_column {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (y : NestedY b s)
    (x z : ExactColumn (s * b) s)
    (hsupport : (x.1 : Finset (Fin (s * b))) =
      (z.1 : Finset (Fin (s * b))))
    (hsign : ∀ r ∈ (x.1 : Finset (Fin (s * b))), x.2 r = z.2 r) :
    (selectionKernel hb hs y).weight x =
      (selectionKernel hb hs y).weight z := by
  have hc := compatible_congr_column y x z hsupport hsign
  by_cases hxy : Compatible y x
  · have hyz := hc.mp hxy
    rw [selectionKernel_weight_of_compatible hb hs _ _ hxy,
      selectionKernel_weight_of_compatible hb hs _ _ hyz]
  · have hyz : ¬ Compatible y z := by simpa [hc] using hxy
    rw [selectionKernel_weight_of_not_compatible hb hs _ _ hxy,
      selectionKernel_weight_of_not_compatible hb hs _ _ hyz]

theorem jointColumnLaw_weight_congr_column {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s) (y : NestedY b s)
    (x z : ExactColumn (s * b) s)
    (hsupport : (x.1 : Finset (Fin (s * b))) =
      (z.1 : Finset (Fin (s * b))))
    (hsign : ∀ r ∈ (x.1 : Finset (Fin (s * b))), x.2 r = z.2 r) :
    (jointColumnLaw hb hs).weight (y, x) =
      (jointColumnLaw hb hs).weight (y, z) := by
  change (nestedYLaw hb s).weight y * (selectionKernel hb hs y).weight x =
    (nestedYLaw hb s).weight y * (selectionKernel hb hs y).weight z
  rw [selectionKernel_weight_congr_column hb hs y x z hsupport hsign]

/-- Mask that flips exactly one physical row. -/
def flipMask {m : ℕ} (q : Fin m) : Fin m → Sign := fun r =>
  if r = q then .minus else .plus

@[simp] theorem flipMask_same {m : ℕ} (q : Fin m) :
    flipMask q q = .minus := by simp [flipMask]

theorem flipMask_of_ne {m : ℕ} {q r : Fin m} (hrq : r ≠ q) :
    flipMask q r = .plus := by simp [flipMask, hrq]

def flipYAt {b s : ℕ} (q : Fin (s * b)) (y : NestedY b s) : NestedY b s :=
  transformY (Equiv.refl _) (flipMask q) y

def flipYAtEquiv {b s : ℕ} (q : Fin (s * b)) :
    NestedY b s ≃ NestedY b s :=
  transformYEquiv (Equiv.refl _) (flipMask q)

@[simp] theorem flatYValue_flipYAt_same {b s : ℕ}
    (q : Fin (s * b)) (y : NestedY b s) :
    flatYValue (flipYAt q y) q = -flatYValue y q := by
  simp [flipYAt, flatYValue, flipMask, actOutcome, yValue_negateOutcome]

theorem transformColumn_flip_off_sameActive {b s : ℕ}
    (x : ExactColumn (s * b) s) (q : Fin (s * b))
    (hq : q ∉ (x.1 : Finset (Fin (s * b)))) :
    (x.1 : Finset (Fin (s * b))) =
        ((transformColumn (Equiv.refl _) (flipMask q) x).1 :
          Finset (Fin (s * b))) ∧
      ∀ r ∈ (x.1 : Finset (Fin (s * b))),
        x.2 r = (transformColumn (Equiv.refl _) (flipMask q) x).2 r := by
  classical
  constructor
  · simp [transformColumn, transformSupport]
  · intro r hr
    have hrq : r ≠ q := by
      intro h
      subst r
      exact hq hr
    simp [transformColumn, flipMask_of_ne hrq]

theorem jointColumnLaw_weight_flipYAt_off {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (q : Fin (s * b))
    (hq : q ∉ (x.1 : Finset (Fin (s * b)))) (y : NestedY b s) :
    (jointColumnLaw hb hs).weight (flipYAt q y, x) =
      (jointColumnLaw hb hs).weight (y, x) := by
  let z := transformColumn (Equiv.refl _) (flipMask q) x
  have hz := transformColumn_flip_off_sameActive x q hq
  calc
    (jointColumnLaw hb hs).weight (flipYAt q y, x) =
        (jointColumnLaw hb hs).weight (flipYAt q y, z) :=
      jointColumnLaw_weight_congr_column hb hs (flipYAt q y) x z hz.1 hz.2
    _ = (jointColumnLaw hb hs).weight (y, x) := by
      exact jointColumnLaw_weight_transform hb hs
        (Equiv.refl _) (flipMask q) y x

/-- Unnormalized first moment of one physical iid coordinate in an X-fiber. -/
def coordinateFiberMoment {b s : ℕ} (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r : Fin (s * b)) : ℝ :=
  ∑ y, (jointColumnLaw hb hs).weight (y, x) * flatYValue y r

theorem coordinateFiberMoment_off {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (q : Fin (s * b))
    (hq : q ∉ (x.1 : Finset (Fin (s * b)))) :
    coordinateFiberMoment hb hs x q = 0 := by
  have hneg : coordinateFiberMoment hb hs x q =
      -coordinateFiberMoment hb hs x q := by
    calc
      coordinateFiberMoment hb hs x q =
          ∑ y, (jointColumnLaw hb hs).weight (flipYAt q y, x) *
            flatYValue (flipYAt q y) q := by
        exact ((flipYAtEquiv q).sum_comp
          (fun y => (jointColumnLaw hb hs).weight (y, x) *
            flatYValue y q)).symm
      _ = ∑ y, -((jointColumnLaw hb hs).weight (y, x) *
            flatYValue y q) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [jointColumnLaw_weight_flipYAt_off hb hs x q hq,
          flatYValue_flipYAt_same]
        ring
      _ = -coordinateFiberMoment hb hs x q := by
        simp [coordinateFiberMoment]
  linarith

/-- Mask which makes a row permutation fix every stored sign of a chosen
exact column. -/
def stabilizerMask {m s : ℕ} (x : ExactColumn m s)
    (pi : Equiv.Perm (Fin m)) : Fin m → Sign :=
  fun r => signMul (x.2 r) (x.2 (pi.symm r))

theorem transformColumn_stabilizer {m s : ℕ}
    (x : ExactColumn m s) (pi : Equiv.Perm (Fin m))
    (hsupport : (x.1 : Finset (Fin m)).map pi.toEmbedding =
      (x.1 : Finset (Fin m))) :
    transformColumn pi (stabilizerMask x pi) x = x := by
  apply Prod.ext
  · apply Subtype.ext
    exact hsupport
  · funext r
    simp [transformColumn, stabilizerMask]

theorem swap_maps_support_self {m s : ℕ} (x : ExactColumn m s)
    (r t : Fin m) (hr : r ∈ (x.1 : Finset (Fin m)))
    (ht : t ∈ (x.1 : Finset (Fin m))) :
    (x.1 : Finset (Fin m)).map (Equiv.swap r t).toEmbedding =
      (x.1 : Finset (Fin m)) := by
  ext u
  rw [show u ∈ (x.1 : Finset (Fin m)).map (Equiv.swap r t).toEmbedding ↔
      (Equiv.swap r t).symm u ∈ (x.1 : Finset (Fin m)) by simp]
  change Equiv.swap r t u ∈ (x.1 : Finset (Fin m)) ↔
    u ∈ (x.1 : Finset (Fin m))
  by_cases hur : u = r
  · subst u
    simp [hr, ht]
  · by_cases hut : u = t
    · subst u
      simp [hr, ht]
    · rw [Equiv.swap_apply_of_ne_of_ne hur hut]

theorem transformColumn_swap_eq {m s : ℕ} (x : ExactColumn m s)
    (r t : Fin m) (hr : r ∈ (x.1 : Finset (Fin m)))
    (ht : t ∈ (x.1 : Finset (Fin m))) :
    transformColumn (Equiv.swap r t)
      (stabilizerMask x (Equiv.swap r t)) x = x :=
  transformColumn_stabilizer x (Equiv.swap r t)
    (swap_maps_support_self x r t hr ht)

@[simp] theorem flatYValue_transformY {b s : ℕ}
    (pi : Equiv.Perm (Fin (s * b))) (eps : Fin (s * b) → Sign)
    (y : NestedY b s) (r : Fin (s * b)) :
    flatYValue (transformY pi eps y) r =
      (eps r).val * flatYValue y (pi.symm r) := by
  simp [flatYValue]

theorem coordinateFiberMoment_swap {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r t : Fin (s * b))
    (hr : r ∈ (x.1 : Finset (Fin (s * b))))
    (ht : t ∈ (x.1 : Finset (Fin (s * b)))) :
    coordinateFiberMoment hb hs x t =
      (stabilizerMask x (Equiv.swap r t) t).val *
        coordinateFiberMoment hb hs x r := by
  let pi : Equiv.Perm (Fin (s * b)) := Equiv.swap r t
  let eps : Fin (s * b) → Sign := stabilizerMask x pi
  have hfix : transformColumn pi eps x = x := by
    exact transformColumn_swap_eq x r t hr ht
  calc
    coordinateFiberMoment hb hs x t =
        ∑ y, (jointColumnLaw hb hs).weight (transformY pi eps y, x) *
          flatYValue (transformY pi eps y) t := by
      exact ((transformYEquiv pi eps).sum_comp
        (fun y => (jointColumnLaw hb hs).weight (y, x) *
          flatYValue y t)).symm
    _ = ∑ y, (jointColumnLaw hb hs).weight (y, x) *
          ((eps t).val * flatYValue y r) := by
      apply Finset.sum_congr rfl
      intro y _
      have hw := jointColumnLaw_weight_transform hb hs pi eps y x
      rw [hfix] at hw
      rw [hw, flatYValue_transformY]
      simp [pi]
    _ = (eps t).val * coordinateFiberMoment hb hs x r := by
      rw [coordinateFiberMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (stabilizerMask x (Equiv.swap r t) t).val *
        coordinateFiberMoment hb hs x r := rfl

theorem aligned_coordinateFiberMoment_eq {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r t : Fin (s * b))
    (hr : r ∈ (x.1 : Finset (Fin (s * b))))
    (ht : t ∈ (x.1 : Finset (Fin (s * b)))) :
    columnValue x r * coordinateFiberMoment hb hs x r =
      columnValue x t * coordinateFiberMoment hb hs x t := by
  have hr' : r ∈ x.1 := Set.powersetCard.mem_coe_iff.mp hr
  have ht' : t ∈ x.1 := Set.powersetCard.mem_coe_iff.mp ht
  rw [coordinateFiberMoment_swap hb hs x r t hr ht,
    columnValue_of_mem x hr', columnValue_of_mem x ht']
  simp [stabilizerMask]
  calc
    (x.2 r).val * coordinateFiberMoment hb hs x r =
        1 * ((x.2 r).val * coordinateFiberMoment hb hs x r) := by ring
    _ = (x.2 t).val ^ 2 *
        ((x.2 r).val * coordinateFiberMoment hb hs x r) := by
      rw [Sign.val_sq]
    _ = (x.2 t).val *
        ((x.2 t).val * (x.2 r).val * coordinateFiberMoment hb hs x r) := by
      ring

/-- Summing coordinate fiber moments against the exact column recovers the
support-size overlap moment. -/
theorem weighted_coordinateFiberMoment_eq_minFiber {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) :
    (∑ r, columnValue x r * coordinateFiberMoment hb hs x r) =
      supportFiberMoment hb hs (fun k => (min k s : ℝ)) x := by
  classical
  rw [supportFiberMoment]
  simp only [coordinateFiberMoment]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : Compatible y x
  · have hoverlap := compatible_inner_eq_min hxy
    calc
      (∑ r, columnValue x r *
          ((jointColumnLaw hb hs).weight (y, x) * flatYValue y r)) =
          (jointColumnLaw hb hs).weight (y, x) *
            (∑ r, columnValue x r * flatYValue y r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = (jointColumnLaw hb hs).weight (y, x) *
          (min (totalSupport y) s : ℝ) := by rw [hoverlap]
  · have hk := selectionKernel_weight_of_not_compatible hb hs y x hxy
    have hj : (jointColumnLaw hb hs).weight (y, x) = 0 := by
      change (nestedYLaw hb s).weight y * (selectionKernel hb hs y).weight x = 0
      rw [hk, mul_zero]
    simp [hj]

theorem weighted_coordinateFiberMoment_eq {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) :
    (∑ r, columnValue x r * coordinateFiberMoment hb hs x r) =
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
        ((s : ℝ) * couplingA (s := s) hb) := by
  rw [weighted_coordinateFiberMoment_eq_minFiber hb hs]
  rw [supportFiberMoment_eq_weight_mul_expect hb hs]
  congr 1
  rw [couplingA]
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  field_simp [hsR]

theorem weighted_coordinateFiberMoment_eq_s_mul_active {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r : Fin (s * b))
    (hr : r ∈ (x.1 : Finset (Fin (s * b)))) :
    (∑ t, columnValue x t * coordinateFiberMoment hb hs x t) =
      (s : ℝ) * (columnValue x r * coordinateFiberMoment hb hs x r) := by
  classical
  have hterm (t : Fin (s * b)) :
      columnValue x t * coordinateFiberMoment hb hs x t =
        if t ∈ (x.1 : Finset (Fin (s * b))) then
          columnValue x r * coordinateFiberMoment hb hs x r
        else 0 := by
    by_cases ht : t ∈ (x.1 : Finset (Fin (s * b)))
    · rw [if_pos ht]
      exact (aligned_coordinateFiberMoment_eq hb hs x r t hr ht).symm
    · rw [if_neg ht]
      have ht' : t ∉ x.1 := fun h =>
        ht (Set.powersetCard.mem_coe_iff.mpr h)
      rw [columnValue_of_notMem x ht', zero_mul]
  calc
    (∑ t : Fin (s * b),
        columnValue x t * coordinateFiberMoment hb hs x t) =
        ∑ t : Fin (s * b),
        if t ∈ (x.1 : Finset (Fin (s * b))) then
          columnValue x r * coordinateFiberMoment hb hs x r else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      exact hterm t
    _ =
        ((x.1 : Finset (Fin (s * b))).card : ℝ) *
          (columnValue x r * coordinateFiberMoment hb hs x r) := by simp
    _ = (s : ℝ) *
        (columnValue x r * coordinateFiberMoment hb hs x r) := by
      rw [x.1.prop]

theorem active_aligned_moment_value {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r : Fin (s * b))
    (hr : r ∈ (x.1 : Finset (Fin (s * b)))) :
    columnValue x r * coordinateFiberMoment hb hs x r =
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
        couplingA (s := s) hb := by
  have hsum1 := weighted_coordinateFiberMoment_eq hb hs x
  have hsum2 := weighted_coordinateFiberMoment_eq_s_mul_active hb hs x r hr
  rw [hsum2] at hsum1
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  nlinarith

theorem coordinateFiberMoment_eq {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r : Fin (s * b)) :
    coordinateFiberMoment hb hs x r =
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
        couplingA (s := s) hb * columnValue x r := by
  classical
  by_cases hr : r ∈ (x.1 : Finset (Fin (s * b)))
  · have hr' : r ∈ x.1 := Set.powersetCard.mem_coe_iff.mp hr
    have ha := active_aligned_moment_value hb hs x r hr
    rw [columnValue_of_mem x hr'] at ha ⊢
    calc
      coordinateFiberMoment hb hs x r =
          1 * coordinateFiberMoment hb hs x r := by ring
      _ = (x.2 r).val ^ 2 * coordinateFiberMoment hb hs x r := by
        rw [Sign.val_sq]
      _ = ((x.2 r).val * coordinateFiberMoment hb hs x r) *
          (x.2 r).val := by ring
      _ = ((exactColumnLaw (exactS_le_rows (s := s) hb)).weight x *
          couplingA (s := s) hb) * (x.2 r).val := by rw [ha]
      _ = _ := by ring
  · have hr' : r ∉ x.1 := fun h =>
        hr (Set.powersetCard.mem_coe_iff.mpr h)
    rw [coordinateFiberMoment_off hb hs x r hr,
      columnValue_of_notMem x hr', mul_zero]

/-- Unscaled coordinate barycenter of the iid ternary column. -/
theorem conditional_barycenter_coordinate {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r : Fin (s * b)) :
    (conditionalYLaw hb hs x).expect (fun y => flatYValue y r) =
      couplingA (s := s) hb * columnValue x r := by
  rw [FiniteLaw.expect]
  simp only [conditionalYLaw_weight]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  change coordinateFiberMoment hb hs x r /
      (exactColumnLaw (exactS_le_rows (s := s) hb)).weight x = _
  rw [coordinateFiberMoment_eq hb hs]
  field_simp [ne_of_gt (exactColumnWeight_pos hb x)]

/-- After inverse-coefficient scaling, the conditional barycenter is exactly
the signed exact-s column. -/
theorem conditional_scaled_barycenter_coordinate {b s : ℕ}
    (hb : 0 < b) (hs : 0 < s)
    (x : ExactColumn (s * b) s) (r : Fin (s * b)) :
    (conditionalYLaw hb hs x).expect
      (fun y => exactScale (s := s) hb * flatYValue y r) =
      columnValue x r := by
  rw [FiniteLaw.expect_smul, conditional_barycenter_coordinate hb hs]
  rw [exactScale]
  have ha := couplingA_pos hb hs
  field_simp [ne_of_gt ha]

end

end SparseFock.UniformExactS
