import Mathlib

open Matrix Polynomial
open scoped BigOperators Classical

/-- Vertices in reverse creation order, with each new block the right summand. -/
def CGraphVertices : List ℕ → Type
  | [] => PEmpty
  | a :: rest => CGraphVertices rest ⊕ Fin a

/-- The complement of the disjoint union with the next complete graph (Definition 2.3). -/
def cGraphFromReverse : (rev : List ℕ) → SimpleGraph (CGraphVertices rev)
  | [] => ⊥
  | a :: rest => ((cGraphFromReverse rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ

def recursiveCGraph (sizes : List ℕ) : SimpleGraph (CGraphVertices sizes.reverse) :=
  cGraphFromReverse sizes.reverse

private def reverseBlockCoordinates : (rev : List ℕ) →
    CGraphVertices rev ≃ (Σ i : Fin rev.length, Fin rev[i])
  | [] =>
    { toFun := PEmpty.elim
      invFun := fun s => Fin.elim0 s.1
      left_inv := fun v => PEmpty.elim v
      right_inv := fun s => Fin.elim0 s.1 }
  | a :: rest =>
    { toFun := fun v => match v with
      | .inr x => ⟨0, x⟩
      | .inl x => let s := reverseBlockCoordinates rest x; ⟨s.1.succ, s.2⟩
      invFun := fun s => Fin.cases
        (motive := fun i => Fin (a :: rest)[i] → (CGraphVertices rest ⊕ Fin a))
        Sum.inr (fun i x => Sum.inl ((reverseBlockCoordinates rest).symm ⟨i, x⟩)) s.1 s.2
      left_inv := by
        intro v
        rcases v with v | v
        · change Sum.inl ((reverseBlockCoordinates rest).symm (reverseBlockCoordinates rest v)) =
              (Sum.inl v : CGraphVertices rest ⊕ Fin a)
          rw [Equiv.symm_apply_apply]
        · rfl
      right_inv := by
        rintro ⟨i, x⟩
        revert x
        induction i using Fin.cases with
        | zero =>
          intro x
          rfl
        | succ j =>
          intro x
          let liftBlock (s : Σ i : Fin rest.length, Fin rest[i]) :
              Σ i : Fin (a :: rest).length, Fin (a :: rest)[i] := ⟨s.1.succ, s.2⟩
          change liftBlock (reverseBlockCoordinates rest ((reverseBlockCoordinates rest).symm ⟨j, x⟩)) =
            liftBlock ⟨j, x⟩
          rw [Equiv.apply_symm_apply] }

private instance cGraphVertexFintype (rev : List ℕ) : Fintype (CGraphVertices rev) :=
  Fintype.ofEquiv _ (reverseBlockCoordinates rev).symm

private def chronologicalBlockIndex (sizes : List ℕ) : Fin sizes.reverse.length ≃ Fin sizes.length :=
  (finCongr List.length_reverse).trans Fin.revPerm

/-- The vertex's actual creation block and its position in that block. -/
def creationBlockCoordinates (sizes : List ℕ) :
    CGraphVertices sizes.reverse ≃ (Σ i : Fin sizes.length, Fin sizes[i]) :=
  (reverseBlockCoordinates sizes.reverse).trans
    (Equiv.sigmaCongr (chronologicalBlockIndex sizes) fun i =>
      finCongr (by
        change sizes.reverse[i.val] = sizes[(chronologicalBlockIndex sizes i).val]
        rw [List.getElem_reverse]
        congr 1
        simp [chronologicalBlockIndex, Fin.revPerm_apply, Fin.val_rev]
        omega))

def cGraphWithinDistance (m i : ℕ) : ℕ := if (m - 1 - i) % 2 = 0 then 2 else 1

def cGraphAcrossDistance (m i : ℕ) : ℕ := 3 - cGraphWithinDistance m i

noncomputable def ordinaryDistanceMatrix (sizes : List ℕ) :
    Matrix (CGraphVertices sizes.reverse) (CGraphVertices sizes.reverse) ℚ :=
  fun u v => ((recursiveCGraph sizes).dist u v : ℚ)

/-- The proposed row sum to block j from any vertex of block i. -/
def ordinaryDistanceQuotient (sizes : List ℕ) :
    Matrix (Fin sizes.length) (Fin sizes.length) ℚ :=
  fun i j => if i = j then
    ((sizes[i] : ℚ) - 1) * cGraphWithinDistance sizes.length i.val
  else (sizes[j] : ℚ) * cGraphAcrossDistance sizes.length (max i.val j.val)

private noncomputable def quotientContinuant (d s : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => 1
  | 1 => d 0
  | n + 2 => d (n + 1) * quotientContinuant d s (n + 1) -
      s n ^ 2 * quotientContinuant d s n

/-- The proposed quotient characteristic polynomial, evaluated by a continuant. -/
noncomputable def ordinaryDistanceQuotientPolynomial (sizes : List ℕ) : ℚ[X] :=
  let m := sizes.length
  let a (i : ℕ) : ℕ := if h : i < m then sizes[i] else 0
  let b (i : ℕ) := (X + C (cGraphWithinDistance m i : ℚ)) * C ((a i : ℚ)⁻¹) -
    C (cGraphWithinDistance m i : ℚ)
  let r (i : ℕ) := C (cGraphAcrossDistance m i : ℚ)
  let d (i : ℕ) := if i + 1 < m then b i + b (i + 1) + 2 * r (i + 1) else b i
  let s (i : ℕ) := -b (i + 1) - r (i + 1)
  (∏ i : Fin m, C (sizes[i] : ℚ)) * quotientContinuant d s m

noncomputable def ordinaryDistanceLocalPolynomial (sizes : List ℕ) : ℚ[X] :=
  ∏ i : Fin sizes.length, (X + C (cGraphWithinDistance sizes.length i.val : ℚ)) ^
    (sizes[i] - 1)

noncomputable def ordinaryDistanceLatticePolynomial (sizes : List ℕ) : ℚ[X] :=
  let B : ℕ := 2 * ((∑ i : Fin sizes.length, sizes[i]) - 1)
  ∏ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (X - C (k : ℚ)) ^ sizes.length

def ordinaryDistanceIntegral (sizes : List ℕ) : Prop :=
  let D : Matrix (CGraphVertices sizes.reverse) (CGraphVertices sizes.reverse) ℝ :=
    fun u v => ((recursiveCGraph sizes).dist u v : ℝ)
  ∀ x : ℝ, Module.End.HasEigenvalue (Matrix.toLin' D) x → ∃ k : ℤ, x = (k : ℝ)

/-- Open Problem 14.6, ordinary-distance clause. -/
def wishpool_target_prop : Prop :=
  (∀ sizes : List ℕ, 2 ≤ sizes.length → (∀ a ∈ sizes, 0 < a) →
    let vertex := (creationBlockCoordinates sizes).symm
    let D := ordinaryDistanceMatrix sizes
    let Q := ordinaryDistanceQuotient sizes
    let P := ordinaryDistanceQuotientPolynomial sizes
    (recursiveCGraph sizes).Connected ∧
    (∀ (i j : Fin sizes.length) (u : Fin sizes[i]),
      Q i j = ∑ v : Fin sizes[j], D (vertex ⟨i, u⟩) (vertex ⟨j, v⟩)) ∧
    Q.charpoly = P ∧
    D.charpoly = P * ordinaryDistanceLocalPolynomial sizes ∧
    (ordinaryDistanceIntegral sizes ↔ P ∣ ordinaryDistanceLatticePolynomial sizes)) ∧
  (∀ a : ℕ, (recursiveCGraph [a]).Connected →
    (ordinaryDistanceMatrix [a]).charpoly = X ∧ ordinaryDistanceIntegral [a])
