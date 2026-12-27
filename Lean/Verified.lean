import Sequence
import Rows
import Row7
import Residual

theorem covered_rows {p m : ℕ} (lo : 4 ≤ p) (hi : p ≤ 100)
    (hm : 2 ≤ m) (fresh : ¬ previous p m)
    (range : m ≤ 24 ∨ (p ≤ 10 ∧ center m + 1 < threshold p)) :
    StrictMaximum p m (predicted p m) ∧ ∃! k, StrictMaximum p m k := by
  suffices h : Peak p m (predicted p m) from
    ⟨(peak_iff _ _ _).mp h, unique_maximum h⟩
  by_cases small : m ≤ 24
  · apply row_spec _ lo hi fresh
    have cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
  · obtain ⟨hp, hB⟩ := range.resolve_left small
    apply extra_spec _ (by omega) hB
    have cases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact extra4
    · exact extra5
    · exact extra6
    · exact extra7
    · exact extra8
    · exact extra9
    · exact extra10
#print axioms covered_rows
