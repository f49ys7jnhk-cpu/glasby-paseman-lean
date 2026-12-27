import Join
import Table

/-- K is defined in Table.lean. The test is equivalent to m = 6*j+1, 1 ≤ j ≤ K p. -/
def exceptionRow (p m : ℕ) : Prop := m%6 = 1 ∧ 1 ≤ m/6 ∧ m/6 ≤ K p
instance (p m : ℕ) : Decidable (exceptionRow p m) := by unfold exceptionRow; infer_instance
def location (p m : ℕ) := if exceptionRow p m then center m + 1 else center m

theorem exception_iff (p m : ℕ) :
    exceptionRow p m ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ K p ∧ m = 6*j+1 := by
  unfold exceptionRow
  constructor
  · intro h
    exact ⟨m/6,h.2.1,h.2.2,by omega⟩
  · rintro ⟨j,h,b,e⟩
    omega

theorem small_location {p m : ℕ} (hp : 4 ≤ p) (hu : p ≤ 100)
    (small : m ≤ 24 ∨ p ≤ 10) : location p m = predicted p m := by
  obtain ⟨u,v,w,k,_⟩ := limits p hp hu
  unfold location predicted exceptionRow
  split <;> split <;> omega

theorem big_direction {p r : ℕ} (hp : 11 ≤ p) (hu : p ≤ 100) (lo : 8 ≤ r) :
    if shifted p r then grows p (3*r+1) r else falls p (3*r+1) r := by
  by_cases e : r+1 < threshold p
  · by_cases h : r ≤ 64
    · exact labels hp hu lo h e
    have a := far_ok (far_all p (by omega) hu) (by omega : 65 ≤ r) e
    unfold SignedEdge at a
    split at a <;> rename_i b
    · rw [ite_eq_left b]; exact a.1
    · rw [ite_eq_right b]; exact a
  obtain ⟨_,_,_,_,k⟩ := limits p (by omega) hu
  have h : ¬ (r%2 = 0 ∧ r/2 ≤ K p) := by omega
  unfold K at h
  simp only [shifted,decide_eq_true_eq,ite_eq_right h]
  exact analytic_fall (by omega) hu (by omega)

def Turn (p m k : ℕ) : Prop := k ≤ m ∧
    (∀ i, i < k → grows p m i) ∧ (∀ i, k ≤ i → i < m → falls p m i)

theorem analytic_turn {p m : ℕ} (hp : 4 ≤ p) (hu : p ≤ 100) (hm : 2 ≤ m)
    (big : threshold p ≤ center m + 1) : Turn p m (center m) := by
  refine ⟨by unfold center; omega, fun i => left_rises p m i (by omega), ?_⟩
  intro i hi _
  exact fall_smaller (by unfold center at hi; omega : m ≤ 3*i+1)
    (analytic_fall hp hu (by omega))

theorem general_turn {p m : ℕ} (hp : 11 ≤ p) (hu : p ≤ 100) (hm : 25 ≤ m) :
    Turn p m (location p m) := by
  have hc : 8 ≤ center m := by unfold center; omega
  have ha : center m + 1 ≤ m := by unfold center; omega
  have down : ∀ r, center m < r → falls p m r := by
    intro r hr
    exact drop_before_boundary (by unfold center at hr; omega)
      (full_edge hp hu (by omega))
  have up := fun i => left_rises p m i (by omega)
  unfold location
  split <;> rename_i e
  · refine ⟨ha,?_,fun i hi _ => down i hi⟩
    intro i hi
    by_cases b : i = center m
    · have dir := big_direction hp hu hc
      unfold exceptionRow at e
      have f : shifted p (center m) = true := by
        unfold shifted
        apply decide_eq_true
        change center m%2 = 0 ∧ center m/2 ≤ K p
        unfold center; omega
      rw [ite_eq_left f] at dir
      have s : 3 * center m + 1 = m := by unfold center; omega
      rw [s] at dir
      subst i; exact dir
    exact up i (by omega)
  · refine ⟨by omega,up,?_⟩
    intro i hi _
    by_cases b : i = center m
    · subst i
      by_cases t : 3*center m+1 = m
      · have dir := big_direction hp hu hc
        unfold exceptionRow at e
        have f : ¬ shifted p (center m) = true := by
          rw [shifted,decide_eq_true_eq]
          change ¬ (center m%2 = 0 ∧ center m/2 ≤ K p)
          omega
        rw [ite_eq_right f,t] at dir
        exact dir
      exact drop_before_boundary (by unfold center at t ⊢; omega) (full_edge hp hu hc)
    exact down i (by omega)
#print axioms general_turn
#print axioms analytic_turn
