import Address
import OneCell

namespace SquarePictures

def existsRow (a row : ℕ) : Matrix37448 a 0 0 :=
  .someCell (rowAddress a row 0)

theorem interpret_existsRow {n a : ℕ} (P : Image37448 n n a) (row : ℕ) :
    interpret37448 P Fin.elim0 (existsRow a row) Fin.elim0 ↔ row < n := by
  simp only [existsRow, interpret37448, interpret_rowAddress, Fin.cases_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact x.1.isLt
  · intro within
    exact ⟨(⟨row, within⟩, ⟨0, by omega⟩), rfl⟩

def sideMatrix (a k : ℕ) : Matrix37448 a 0 0 :=
  .conj (existsRow a k) (.neg (existsRow a (k + 1)))

theorem interpret_sideMatrix {n a : ℕ} (P : Image37448 n n a) (k : ℕ) :
    interpret37448 P Fin.elim0 (sideMatrix a k) Fin.elim0 ↔ n = k + 1 := by
  simp only [sideMatrix, interpret37448, interpret_existsRow]
  omega

def contradictionMatrix (a : ℕ) : Matrix37448 a 0 0 :=
  let p : Matrix37448 a 0 0 := .someCell (.same 0 0)
  .conj p (.neg p)

@[simp] theorem interpret_contradictionMatrix {n a : ℕ} (P : Image37448 n n a) :
    ¬ interpret37448 P Fin.elim0 (contradictionMatrix a) Fin.elim0 := by
  intro valid
  exact valid.2 valid.1

def conjunction {a : ℕ} : List (Matrix37448 a 0 0) → Matrix37448 a 0 0
  | [] => .neg (contradictionMatrix a)
  | item :: rest => .conj item (conjunction rest)

theorem interpret_conjunction {n a : ℕ} (P : Image37448 n n a)
    (items : List (Matrix37448 a 0 0)) :
    interpret37448 P Fin.elim0 (conjunction items) Fin.elim0 ↔
      ∀ item ∈ items, interpret37448 P Fin.elim0 item Fin.elim0 := by
  induction items with
  | nil => simp [conjunction, interpret37448]
  | cons item rest ih => simp [conjunction, interpret37448, ih]

noncomputable def imageMatrix {a : ℕ} (k : ℕ) (picture : Image37448 (k+1) (k+1) a) :
    Matrix37448 a 0 0 :=
  .conj (sideMatrix a k)
    (conjunction ((Finset.univ : Finset (Cell37448 (k+1) (k+1))).toList.map
      (fun x => letterAt x.1.val x.2.val (picture x))))

theorem interpret_imageMatrix_at_size {a : ℕ} (k : ℕ)
    (picture input : Image37448 (k+1) (k+1) a) :
    interpret37448 input Fin.elim0 (imageMatrix k picture) Fin.elim0 ↔ input = picture := by
  simp only [imageMatrix, interpret37448, interpret_sideMatrix, interpret_conjunction,
    List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, true_and,
    interpret_letterAt]
  constructor
  · intro check
    funext x
    obtain ⟨y, row, col, ink⟩ := check x
    have same : y = x := Prod.ext (Fin.ext row) (Fin.ext col)
    simpa only [same] using ink
  · rintro rfl x
    exact ⟨x, rfl, rfl, rfl⟩

theorem interpret_imageMatrix_wrong_size {a n : ℕ} (k : ℕ)
    (picture : Image37448 (k+1) (k+1) a) (input : Image37448 n n a) (hne : n ≠ k+1) :
    ¬ interpret37448 input Fin.elim0 (imageMatrix k picture) Fin.elim0 := by
  intro valid
  exact hne ((interpret_sideMatrix input k).mp valid.1)

def disjunction {a : ℕ} (p q : Combination37448 a) : Combination37448 a :=
  .neg (.conj (.neg p) (.neg q))

@[simp] theorem eval_disjunction {a n : ℕ} (P : Image37448 n n a) (p q : Combination37448 a) :
    eval37448 P (disjunction p q) ↔ eval37448 P p ∨ eval37448 P q := by
  classical
  simp only [disjunction, eval37448]
  tauto

def union {a : ℕ} : List (Combination37448 a) → Combination37448 a
  | [] => firstOrder (contradictionMatrix a)
  | item :: rest => disjunction item (union rest)

theorem eval_union {a n : ℕ} (P : Image37448 n n a) (items : List (Combination37448 a)) :
    eval37448 P (union items) ↔ ∃ item ∈ items, eval37448 P item := by
  induction items with
  | nil => simp [union, eval_firstOrder, interpret_contradictionMatrix]
  | cons item rest ih => simp [union, ih]

noncomputable def compileSize {a : ℕ} (k : ℕ) (f : Image37448 (k+1) (k+1) a → Prop) :
    Combination37448 a := by
  classical
  exact union ((Finset.univ.filter f).toList.map (fun p => firstOrder (imageMatrix k p)))

theorem eval_compileSize {a : ℕ} (k : ℕ) (f : Image37448 (k+1) (k+1) a → Prop)
    (input : Image37448 (k+1) (k+1) a) :
    eval37448 input (compileSize k f) ↔ f input := by
  classical
  rw [compileSize, eval_union]
  constructor
  · rintro ⟨item, member, valid⟩
    obtain ⟨picture, selected, rfl⟩ := List.mem_map.mp member
    have correct := (interpret_imageMatrix_at_size k picture input).mp
      ((eval_firstOrder input (imageMatrix k picture)).mp valid)
    rw [correct]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp selected)).2
  · intro accepts
    refine ⟨firstOrder (imageMatrix k input), ?_, ?_⟩
    · exact List.mem_map.mpr
        ⟨input, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, accepts⟩), rfl⟩
    · exact (eval_firstOrder input (imageMatrix k input)).mpr
        ((interpret_imageMatrix_at_size k input input).mpr rfl)

theorem eval_compileSize_wrong_size {a n : ℕ} (k : ℕ)
    (f : Image37448 (k+1) (k+1) a → Prop) (input : Image37448 n n a) (hne : n ≠ k+1) :
    ¬ eval37448 input (compileSize k f) := by
  classical
  rw [compileSize, eval_union]
  rintro ⟨item, member, valid⟩
  obtain ⟨picture, _, rfl⟩ := List.mem_map.mp member
  exact interpret_imageMatrix_wrong_size k picture input hne
    ((eval_firstOrder input (imageMatrix k picture)).mp valid)

theorem collapse_bounded {a k : ℕ} (p : Sentence37448 a true k 0) (bound : ℕ) :
    ∃ q : Combination37448 a, ∀ n : ℕ, 0 < n → n ≤ bound →
      ∀ P : Image37448 n n a, holds37448 P p Fin.elim0 ↔ eval37448 P q := by
  classical
  induction bound with
  | zero =>
      exact ⟨union [], fun n pos within => (by omega : False).elim⟩
  | succ bound ih =>
      obtain ⟨previous, agrees⟩ := ih
      let atBound := compileSize bound (fun P => holds37448 P p Fin.elim0)
      let lowerSizes : Combination37448 a := .conj previous (firstOrder (.neg (sideMatrix a bound)))
      refine ⟨disjunction lowerSizes atBound, fun n positive within P => ?_⟩
      rw [eval_disjunction]
      simp only [lowerSizes, eval37448, eval_firstOrder, interpret37448, interpret_sideMatrix]
      by_cases exactSize : n = bound + 1
      · subst n
        simpa only [not_true_eq_false, and_false, false_or] using
          (eval_compileSize bound (fun P => holds37448 P p Fin.elim0) P).symm
      · have absent : ¬ eval37448 P atBound :=
          eval_compileSize_wrong_size bound (fun P => holds37448 P p Fin.elim0) P exactSize
        simp only [exactSize, not_false_eq_true, and_true, absent, or_false]
        exact agrees n positive (by omega) P

end SquarePictures

#print axioms SquarePictures.collapse_bounded
