-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance

open D5.S3.Combinatorics.SpectralGraph.MandalMannaCGraphDistance
open D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation (cGraph)
open scoped Classical

private theorem quotient_row_sum
    (sizes : List ℕ) (hm : 2 ≤ sizes.length) (ha : ∀ a ∈ sizes, 0 < a)
    (i j : Fin sizes.length) (u : Fin sizes[i]) :
    ordinaryDistanceQuotient sizes i j =
      ∑ v : Fin sizes[j], ordinaryDistanceMatrix sizes
        ((creationBlockCoordinates sizes).symm ⟨i, u⟩)
        ((creationBlockCoordinates sizes).symm ⟨j, v⟩) := by
  let w : ℚ := cGraphWithinDistance sizes.length i.val
  let t : ℚ := cGraphAcrossDistance sizes.length (max i.val j.val)
  have hd (v : Fin sizes[j]) :
      ordinaryDistanceMatrix sizes ((creationBlockCoordinates sizes).symm ⟨i, u⟩)
        ((creationBlockCoordinates sizes).symm ⟨j, v⟩) =
        if (⟨i, u⟩ : Σ k : Fin sizes.length, Fin sizes[k]) = ⟨j, v⟩ then 0
        else if i = j then w else t := by
    let e := chronologicalCoordinates sizes
    let x := e.symm ⟨i, u⟩
    let y := e.symm ⟨j, v⟩
    have h := congrArg (fun n : ℕ => (n : ℚ)) ((registered_result.1 sizes hm ha).2.1 x y)
    rw [show chronologicalCoordinates sizes x = ⟨i, u⟩ from e.apply_symm_apply _,
      show chronologicalCoordinates sizes y = ⟨j, v⟩ from e.apply_symm_apply _] at h
    have native :
        ordinaryDistanceMatrix sizes ((creationBlockCoordinates sizes).symm ⟨i, u⟩)
          ((creationBlockCoordinates sizes).symm ⟨j, v⟩) = ((cGraph sizes).dist x y : ℚ) := by
      rfl'
    rw [native, h]
    simp only [blockDistance, apply_ite (fun n : ℕ => (n : ℚ)), Nat.cast_zero]
    rfl'
  by_cases hij : i = j
  · subst j
    calc
      ordinaryDistanceQuotient sizes i i = ∑ v : Fin sizes[i], (w - if u = v then w else 0) := by
        simp [ordinaryDistanceQuotient, Finset.sum_sub_distrib, sub_mul, w]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hd]
        by_cases huv : u = v <;> simp [huv]
  · calc
      ordinaryDistanceQuotient sizes i j = ∑ _v : Fin sizes[j], t := by
        simp [ordinaryDistanceQuotient, hij, t]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hd]
        have huv : (⟨i, u⟩ : Σ k : Fin sizes.length, Fin sizes[k]) ≠ ⟨j, v⟩ :=
          fun h => hij (congrArg Sigma.fst h)
        simp [huv, hij]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_⟩
  · intro sizes hm ha
    obtain ⟨hConn, _, hEntries, hQuotient, hDistance, hIntegral⟩ := registered_result.1 sizes hm ha
    refine ⟨Eq.mp (by rfl') hConn, quotient_row_sum sizes hm ha, ?_,
      Eq.mp (by rfl') hDistance, Eq.mp (by rfl') hIntegral⟩
    have hQ :
        Q (fun i : Fin sizes.length => sizes[i]) (fun i => cNat sizes.length i)
            (fun i => rNat sizes.length i) = ordinaryDistanceQuotient sizes := by
      ext i j
      exact hEntries i j
    rw [← hQ]
    exact Eq.mp (by rfl') hQuotient
  · exact Eq.mp (by rfl') registered_result.2
