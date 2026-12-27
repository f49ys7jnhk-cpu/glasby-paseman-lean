import Extended
import Certificates
import Analytic

theorem early_block (r : ℕ) (lo : 8 ≤ r) (hi : r ≤ 64) : blockTest r = true := by
  by_cases h8 : r = 8
  · subst r; exact block8
  by_cases h9 : r = 9
  · subst r; exact block9
  by_cases h10 : r = 10
  · subst r; exact block10
  by_cases h11 : r = 11
  · subst r; exact block11
  by_cases h12 : r = 12
  · subst r; exact block12
  by_cases h13 : r = 13
  · subst r; exact block13
  by_cases h14 : r = 14
  · subst r; exact block14
  by_cases h15 : r = 15
  · subst r; exact block15
  by_cases h16 : r = 16
  · subst r; exact block16
  by_cases h17 : r = 17
  · subst r; exact block17
  by_cases h18 : r = 18
  · subst r; exact block18
  by_cases h19 : r = 19
  · subst r; exact block19
  by_cases h20 : r = 20
  · subst r; exact block20
  by_cases h21 : r = 21
  · subst r; exact block21
  by_cases h22 : r = 22
  · subst r; exact block22
  by_cases h23 : r = 23
  · subst r; exact block23
  by_cases h24 : r = 24
  · subst r; exact block24
  by_cases h25 : r = 25
  · subst r; exact block25
  by_cases h26 : r = 26
  · subst r; exact block26
  by_cases h27 : r = 27
  · subst r; exact block27
  by_cases h28 : r = 28
  · subst r; exact block28
  by_cases h29 : r = 29
  · subst r; exact block29
  by_cases h30 : r = 30
  · subst r; exact block30
  by_cases h31 : r = 31
  · subst r; exact block31
  by_cases h32 : r = 32
  · subst r; exact block32
  by_cases h33 : r = 33
  · subst r; exact block33
  by_cases h34 : r = 34
  · subst r; exact block34
  by_cases h35 : r = 35
  · subst r; exact block35
  by_cases h36 : r = 36
  · subst r; exact block36
  by_cases h37 : r = 37
  · subst r; exact block37
  by_cases h38 : r = 38
  · subst r; exact block38
  by_cases h39 : r = 39
  · subst r; exact block39
  by_cases h40 : r = 40
  · subst r; exact block40
  by_cases h41 : r = 41
  · subst r; exact block41
  by_cases h42 : r = 42
  · subst r; exact block42
  by_cases h43 : r = 43
  · subst r; exact block43
  by_cases h44 : r = 44
  · subst r; exact block44
  by_cases h45 : r = 45
  · subst r; exact block45
  by_cases h46 : r = 46
  · subst r; exact block46
  by_cases h47 : r = 47
  · subst r; exact block47
  by_cases h48 : r = 48
  · subst r; exact block48
  by_cases h49 : r = 49
  · subst r; exact block49
  by_cases h50 : r = 50
  · subst r; exact block50
  by_cases h51 : r = 51
  · subst r; exact block51
  by_cases h52 : r = 52
  · subst r; exact block52
  by_cases h53 : r = 53
  · subst r; exact block53
  by_cases h54 : r = 54
  · subst r; exact block54
  by_cases h55 : r = 55
  · subst r; exact block55
  by_cases h56 : r = 56
  · subst r; exact block56
  by_cases h57 : r = 57
  · subst r; exact block57
  by_cases h58 : r = 58
  · subst r; exact block58
  by_cases h59 : r = 59
  · subst r; exact block59
  by_cases h60 : r = 60
  · subst r; exact block60
  by_cases h61 : r = 61
  · subst r; exact block61
  by_cases h62 : r = 62
  · subst r; exact block62
  by_cases h63 : r = 63
  · subst r; exact block63
  have e : r = 64 := by omega
  subst r; exact block64

theorem far_all (p : ℕ) (hp : 4 ≤ p) (hu : p ≤ 100) : farTest p = true := by
  by_cases b4 : p < 25
  · have h : farTest (p-4+4) = true :=
      every_spec (f := fun i => farTest (i+4)) (n := 21) cert4 (p-4) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 4 ≤ p)] at h
  by_cases b25 : p < 45
  · have h : farTest (p-25+25) = true :=
      every_spec (f := fun i => farTest (i+25)) (n := 20) cert25 (p-25) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 25 ≤ p)] at h
  by_cases b45 : p < 65
  · have h : farTest (p-45+45) = true :=
      every_spec (f := fun i => farTest (i+45)) (n := 20) cert45 (p-45) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 45 ≤ p)] at h
  by_cases b65 : p < 85
  · have h : farTest (p-65+65) = true :=
      every_spec (f := fun i => farTest (i+65)) (n := 20) cert65 (p-65) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 65 ≤ p)] at h
  by_cases b85 : p < 101
  · have h : farTest (p-85+85) = true :=
      every_spec (f := fun i => farTest (i+85)) (n := 16) cert85 (p-85) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 85 ≤ p)] at h
  omega

theorem full_edge {p r : ℕ} (hp : 11 ≤ p) (hu : p ≤ 100) (lo : 8 ≤ r) : Edge p r := by
  by_cases e : r+1 < threshold p
  · by_cases b : r ≤ 64
    · exact block_ok hp hu e (early_block r lo b)
    have h := far_ok (far_all p (by omega) hu) (by omega : 65 ≤ r) e
    unfold SignedEdge at h
    split at h
    · exact .inr h
    · exact .inl h
  exact .inl (analytic_fall (by omega) hu (by omega))
#print axioms full_edge
