import Position
import Gap
import Verified

theorem test_turn {p m k : ℕ} (h : testPeak p m k = true) : Turn p m k := by
  rw [testPeak, Bool.and_eq_true] at h
  have b : k ≤ m := of_decide_eq_true h.1
  refine ⟨b,?_,?_⟩
  · intro t ht
    have a := every_spec h.2 t (by omega)
    simp only [ite_eq_left ht, decide_eq_true_eq] at a
    exact a
  · intro t ht tm
    have a := every_spec h.2 t tm
    simp only [ite_eq_right (Nat.not_lt.mpr ht), decide_eq_true_eq] at a
    exact a

theorem finite_turn {p m : ℕ} (lo : 4 ≤ p) (hi : p ≤ 100)
    (hm : 2 ≤ m) (range : m ≤ 24 ∨ (p ≤ 10 ∧ center m + 1 < threshold p)) :
    Turn p m (predicted p m) := by
  by_cases fresh : ¬ previous p m
  swap
  · have q := Classical.byContradiction fresh
    obtain ⟨rfl,hp⟩ := q
    have a := original_positions hp
    have b : predicted p 7 = 2 ∨ predicted p 7 = 3 := by
      rcases hp with rfl | rfl <;> decide
    refine ⟨a.1,?_,?_⟩
    · intro i u
      by_cases e : i < 2
      · exact left_rises p 7 i (by omega) e
      have t : i+1 = predicted p 7 := by omega
      unfold grows
      rw [t]
      exact a.2 i (by omega) (by omega)
    · intro i u v
      by_cases e : 3 ≤ i
      · exact right_falls p 7 i (by omega) (by omega) (by omega)
      have t : i = predicted p 7 := by omega
      subst i
      exact a.2 _ (by omega) (by omega)
  by_cases small : m ≤ 24
  · have rr : row m = true := by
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
    have a : rowCheck m (p-4+4) = true := every_spec rr (p-4) (by omega)
    rw [Nat.sub_add_cancel lo, rowCheck, ite_eq_right fresh] at a
    exact test_turn a
  · obtain ⟨hp, hB⟩ := range.resolve_left small
    have rr : extra p = true := by
      have cases : p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact extra4
      · exact extra5
      · exact extra6
      · exact extra7
      · exact extra8
      · exact extra9
      · exact extra10
    unfold center at hB
    have a : testPeak p (m-25+25) (predicted p (m-25+25)) = true :=
      every_spec rr (m-25) (by omega)
    rw [Nat.sub_add_cancel (by omega : 25 ≤ m)] at a
    exact test_turn a

theorem all_turns (p m : ℕ) (hp : 4 ≤ p) (hu : p ≤ 100) (hm : 2 ≤ m) :
    Turn p m (location p m) := by
  by_cases a : m ≤ 24
  · rw [small_location hp hu (.inl a)]
    exact finite_turn hp hu hm (.inl a)
  by_cases b : p ≤ 10
  · by_cases c : center m + 1 < threshold p
    · rw [small_location hp hu (.inr b)]
      exact finite_turn hp hu hm (.inr ⟨b,c⟩)
    rw [small_location hp hu (.inr b)]
    have e : predicted p m = center m := by unfold predicted; split <;> omega
    rw [e]
    exact analytic_turn hp hu hm (by omega)
  exact general_turn (by omega) hu (by omega)

/-- Theorem 1, in the rational numbers. The two slope assertions are on
    every adjacent pair on its stated side, including the step into the peak. -/
theorem glasby_paseman (p m : ℕ) (hp : 4 ≤ p) (hu : p ≤ 100) (hm : 2 ≤ m) :
    let k := location p m
    (∀ i, i < k → F p m i < F p m (i+1)) ∧
    (∀ i, k ≤ i → i < m → F p m (i+1) < F p m i) ∧
    StrictMaximum p m k ∧ ∃! j, StrictMaximum p m j := by
  obtain ⟨b,a,c⟩ := all_turns p m hp hu hm
  have t := peak_of_turn b a c
  exact ⟨fun i u => (below_iff _ _ _ _).mp (a i u),
    fun i u v => (below_iff _ _ _ _).mp (c i u v),
    (peak_iff _ _ _).mp t, unique_maximum t⟩

#print glasby_paseman
#print axioms glasby_paseman
