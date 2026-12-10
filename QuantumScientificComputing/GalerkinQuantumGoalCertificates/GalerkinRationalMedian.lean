module

public import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RecordedMedianProgram

/-!
# Counted rational median without length scans


Insertion pays for every rational comparison when that comparison is
made. Selection reads through a supplied index. The median and the
comparison count agree with the library's specification.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.MonteCarloMean.LayeredMean

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

@[expose] def galInsertRational (x : ℚ) : List ℚ → List ℚ × ℕ
  | [] => ([x],0)
  | y :: ys =>
    if x ≤ y then
      (x :: y :: ys,1)
    else
      let p := galInsertRational x ys
      (y :: p.1,p.2+1)

@[expose] def galSortRational : List ℚ → List ℚ × ℕ
  | [] => ([],0)
  | x :: xs =>
    let p := galSortRational xs
    let q := galInsertRational x p.1
    (q.1,p.2+q.2)

@[expose] def galSelectRational : ℕ → List ℚ → ℚ
  | _, [] => 0
  | 0, x :: _ => x
  | k+1, _ :: xs => galSelectRational k xs

@[expose] def galRecordedMedian (r : ℕ) (x : List ℚ) : ℚ × ℕ :=
  let p := galSortRational x
  (galSelectRational r p.1,p.2)

private theorem gal_insert_rational_eq (x : ℚ) (l : List ℚ) :
    galInsertRational x l = ((insertSortedCountedRat x l).1,(insertSortedCountedRat x l).2.1) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≤ y <;> simp [galInsertRational, insertSortedCountedRat, h, ih]

private theorem gal_sort_rational_eq (l : List ℚ) :
    galSortRational l = ((insertionSortCountedRat l).1,(insertionSortCountedRat l).2.1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [galSortRational, ih, gal_insert_rational_eq, insertionSortCountedRat]

private theorem gal_select_rational_eq (r : ℕ) (l : List ℚ) :
    galSelectRational r l = l.getD r 0 := by
  induction l generalizing r with
  | nil => cases r <;> rfl
  | cons x xs ih =>
    cases r with
    | zero => rfl
    | succ r => exact ih r

theorem gal_recorded_median_correct (r : ℕ) (v : Fin (2*r+1) → ℚ) :
    (galRecordedMedian r (List.ofFn v)).1 = nativeRationalMedian r v := by
  rw [galRecordedMedian, gal_sort_rational_eq, gal_select_rational_eq]
  exact recordedMedianProgram_correct r v

/-- The counter reports the comparisons of this exact median. Reading
the public rank takes at most its successor in list cells. -/
theorem gal_recorded_median_comparisons (r : ℕ) (l : List ℚ) :
    (galRecordedMedian r l).2 ≤ l.length*l.length := by
  rw [galRecordedMedian, gal_sort_rational_eq]
  exact insertionSortCountedRat_cost_le l

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
