import Prize.Erdos470.Gap
import Registry470.Criterion

/-!
# Prime intervals and certified primitive weird numbers

The imported divisor criterion is the checked R3.H1 proof in LeftToSolve. Its
divisor arguments credit @ivillar and @biondadave. Koa Okano contributed the
new arithmetic windows and these certificates with OpenAI Codex.
-/

namespace PrizeFormalizations.Erdos470

open OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1

/-- Infinitely many simultaneous hits would settle the original question. -/
theorem infiniteOfPrimeWindows
    (hits : ∀ J : ℕ, ∃ j x y : ℕ, let v := 2^j
      J ≤ j ∧ x ≤ v ∧ y ≤ v ∧
        (262144*v^3-(2048*v^2+20*v+2*y+5)).Prime ∧
        (262144*v^3+(2048*v^2+16*v+2*x+1)).Prime) :
    Set.Infinite Erdos470.PrimitiveWeird :=
  OMA.R_Erdos470_erdos_470_parts_ii_R3.main OMA.solution
    (main OMA.PrimitiveWeirdWindows.gap (hitsOfCubicWindows hits))

/-- One prime in each interval gives a primitive weird number. -/
theorem primitiveOfCubicWindow (j x y : ℕ) (hj : 2 ≤ j) (hx : x ≤ 2^j) (hy : y ≤ 2^j) :
    let v := 2^j
    let p := 262144*v^3-(2048*v^2+20*v+2*y+5)
    let q := 262144*v^3+(2048*v^2+16*v+2*x+1)
    p.Prime → q.Prime → Erdos470.PrimitiveWeird (2^(16+3*j)*p*q) := by
  dsimp only
  intro hp hq
  let v : ℕ := 2^j
  let M := 131072*v^3
  let a := 2048*v^2+20*v+2*y+5
  let b := 2048*v^2+16*v+2*x+1
  have scale : 2^(16+3*j+1) = M := by
    rw [show 16+3*j+1 = 17+j*3 by omega, pow_add, pow_mul]
    norm_num [v,M]
  have large : 4 ≤ v := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have dbl : 2*M = 262144*v^3 := by dsimp [M]; ring
  obtain ⟨u,t,r,hw⟩ := cubicWindows v x y large hx hy
  obtain ⟨pl,ql,ne,pos,avoid⟩ := OMA.PrimitiveWeirdWindows.gap M a b u t r hw
  change Erdos470.PrimitiveWeird (2^(16+3*j)*(262144*v^3-a)*(262144*v^3+b))
  rw [← dbl]
  apply OMA.solution (16+3*j) (2*M-a) (2*M+b)
  · simpa only [dbl] using hp
  · simpa only [dbl] using hq
  · simpa only [scale] using pl
  · simpa only [scale] using ql
  · exact ne
  · simpa only [scale] using pos
  · intro i l _ _
    simpa only [scale] using avoid i l

private theorem divisorInList (fs : List (ℕ × ℕ)) {r : ℕ} (hr : r.Prime)
    (h : r ∣ (fs.map (fun z => z.1 ^ z.2)).prod) : ∃ z ∈ fs, r ∣ z.1 := by
  induction fs with
  | nil => simp [hr.not_dvd_one] at h
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons, hr.dvd_mul] at h
    rcases h with h | h
    · exact ⟨z, List.mem_cons_self, hr.dvd_of_dvd_pow h⟩
    · obtain ⟨u, hu, hd⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, hd⟩

private theorem lucasList {n g : ℕ} (fs : List (ℕ × ℕ))
    (product : n - 1 = (fs.map (fun z => z.1 ^ z.2)).prod)
    (one : (g : ZMod n) ^ (n - 1) = 1)
    (tests : ∀ z ∈ fs, z.1.Prime ∧ (g : ZMod n) ^ ((n - 1) / z.1) ≠ 1) :
    n.Prime := by
  apply lucas_primality n (g : ZMod n) one
  intro r hr hd
  rw [product] at hd
  obtain ⟨z, hz, hdiv⟩ := divisorInList fs hr hd
  obtain ⟨hp, test⟩ := tests z hz
  have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hdiv
  rwa [eq]

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_1249 : Nat.Prime 1249 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_601 : Nat.Prime 601 := by norm_num

private theorem prime_31253 : Nat.Prime 31253 := by
  apply lucasList (g := 2) [(2, 2), (13, 1), (601, 1)]
  · decide
  · change (2 : ZMod 31253) ^ 31252 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 31253) ^ 15626 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_13, ?_⟩
      change (2 : ZMod 31253) ^ 2404 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_601, ?_⟩
      change (2 : ZMod 31253) ^ 52 ≠ 1
      reduce_mod_char
      decide

private theorem prime_62507 : Nat.Prime 62507 := by
  apply lucasList (g := 2) [(2, 1), (31253, 1)]
  · decide
  · change (2 : ZMod 62507) ^ 62506 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 62507) ^ 31253 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_31253, ?_⟩
      change (2 : ZMod 62507) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem prime_8587836731 : Nat.Prime 8587836731 := by
  apply lucasList (g := 2) [(2, 1), (5, 1), (11, 1), (1249, 1), (62507, 1)]
  · decide
  · change (2 : ZMod 8587836731) ^ 8587836730 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 8587836731) ^ 4293918365 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (2 : ZMod 8587836731) ^ 1717567346 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_11, ?_⟩
      change (2 : ZMod 8587836731) ^ 780712430 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_1249, ?_⟩
      change (2 : ZMod 8587836731) ^ 6875770 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_62507, ?_⟩
      change (2 : ZMod 8587836731) ^ 137390 ≠ 1
      reduce_mod_char
      decide

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_8592032257 : Nat.Prime 8592032257 := by
  apply lucasList (g := 10) [(2, 9), (3, 1), (19, 1), (37, 1), (73, 1), (109, 1)]
  · decide
  · change (10 : ZMod 8592032257) ^ 8592032256 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (10 : ZMod 8592032257) ^ 4296016128 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (10 : ZMod 8592032257) ^ 2864010752 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_19, ?_⟩
      change (10 : ZMod 8592032257) ^ 452212224 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_37, ?_⟩
      change (10 : ZMod 8592032257) ^ 232217088 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_73, ?_⟩
      change (10 : ZMod 8592032257) ^ 117699072 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_109, ?_⟩
      change (10 : ZMod 8592032257) ^ 78825984 ≠ 1
      reduce_mod_char
      decide

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_1481 : Nat.Prime 1481 := by norm_num

private theorem prime_797 : Nat.Prime 797 := by norm_num

private theorem prime_473419 : Nat.Prime 473419 := by
  apply lucasList (g := 2) [(2, 1), (3, 3), (11, 1), (797, 1)]
  · decide
  · change (2 : ZMod 473419) ^ 473418 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 473419) ^ 236709 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (2 : ZMod 473419) ^ 157806 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_11, ?_⟩
      change (2 : ZMod 473419) ^ 43038 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_797, ?_⟩
      change (2 : ZMod 473419) ^ 594 ≠ 1
      reduce_mod_char
      decide

private theorem prime_68711086823 : Nat.Prime 68711086823 := by
  apply lucasList (g := 5) [(2, 1), (7, 2), (1481, 1), (473419, 1)]
  · decide
  · change (5 : ZMod 68711086823) ^ 68711086822 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (5 : ZMod 68711086823) ^ 34355543411 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_7, ?_⟩
      change (5 : ZMod 68711086823) ^ 9815869546 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_1481, ?_⟩
      change (5 : ZMod 68711086823) ^ 46395062 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_473419, ?_⟩
      change (5 : ZMod 68711086823) ^ 145138 ≠ 1
      reduce_mod_char
      decide

private theorem prime_167 : Nat.Prime 167 := by norm_num

private theorem prime_541 : Nat.Prime 541 := by norm_num

private theorem prime_2113 : Nat.Prime 2113 := by norm_num

private theorem prime_25357 : Nat.Prime 25357 := by
  apply lucasList (g := 2) [(2, 2), (3, 1), (2113, 1)]
  · decide
  · change (2 : ZMod 25357) ^ 25356 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 25357) ^ 12678 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (2 : ZMod 25357) ^ 8452 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_2113, ?_⟩
      change (2 : ZMod 25357) ^ 12 ≠ 1
      reduce_mod_char
      decide

private theorem prime_68727866371 : Nat.Prime 68727866371 := by
  apply lucasList (g := 10) [(2, 1), (3, 1), (5, 1), (167, 1), (541, 1), (25357, 1)]
  · decide
  · change (10 : ZMod 68727866371) ^ 68727866370 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (10 : ZMod 68727866371) ^ 34363933185 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (10 : ZMod 68727866371) ^ 22909288790 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (10 : ZMod 68727866371) ^ 13745573274 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_167, ?_⟩
      change (10 : ZMod 68727866371) ^ 411544110 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_541, ?_⟩
      change (10 : ZMod 68727866371) ^ 127038570 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_25357, ?_⟩
      change (10 : ZMod 68727866371) ^ 2710410 ≠ 1
      reduce_mod_char
      decide

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_1667 : Nat.Prime 1667 := by norm_num

private theorem prime_193373 : Nat.Prime 193373 := by
  apply lucasList (g := 2) [(2, 2), (29, 1), (1667, 1)]
  · decide
  · change (2 : ZMod 193373) ^ 193372 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 193373) ^ 96686 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_29, ?_⟩
      change (2 : ZMod 193373) ^ 6668 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_1667, ?_⟩
      change (2 : ZMod 193373) ^ 116 ≠ 1
      reduce_mod_char
      decide

private theorem prime_386747 : Nat.Prime 386747 := by
  apply lucasList (g := 2) [(2, 1), (193373, 1)]
  · decide
  · change (2 : ZMod 386747) ^ 386746 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 386747) ^ 193373 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_193373, ?_⟩
      change (2 : ZMod 386747) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem prime_7734941 : Nat.Prime 7734941 := by
  apply lucasList (g := 10) [(2, 2), (5, 1), (386747, 1)]
  · decide
  · change (10 : ZMod 7734941) ^ 7734940 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (10 : ZMod 7734941) ^ 3867470 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (10 : ZMod 7734941) ^ 1546988 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_386747, ?_⟩
      change (10 : ZMod 7734941) ^ 20 ≠ 1
      reduce_mod_char
      decide

private theorem prime_549722256871 : Nat.Prime 549722256871 := by
  apply lucasList (g := 3) [(2, 1), (3, 1), (5, 1), (23, 1), (103, 1), (7734941, 1)]
  · decide
  · change (3 : ZMod 549722256871) ^ 549722256870 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (3 : ZMod 549722256871) ^ 274861128435 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (3 : ZMod 549722256871) ^ 183240752290 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (3 : ZMod 549722256871) ^ 109944451374 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_23, ?_⟩
      change (3 : ZMod 549722256871) ^ 23900967690 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_103, ?_⟩
      change (3 : ZMod 549722256871) ^ 5337109290 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_7734941, ?_⟩
      change (3 : ZMod 549722256871) ^ 71070 ≠ 1
      reduce_mod_char
      decide

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_211 : Nat.Prime 211 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_98528561 : Nat.Prime 98528561 := by
  apply lucasList (g := 3) [(2, 4), (5, 1), (13, 1), (211, 1), (449, 1)]
  · decide
  · change (3 : ZMod 98528561) ^ 98528560 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (3 : ZMod 98528561) ^ 49264280 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (3 : ZMod 98528561) ^ 19705712 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_13, ?_⟩
      change (3 : ZMod 98528561) ^ 7579120 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_211, ?_⟩
      change (3 : ZMod 98528561) ^ 466960 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_449, ?_⟩
      change (3 : ZMod 98528561) ^ 219440 ≠ 1
      reduce_mod_char
      decide

private theorem prime_549789370381 : Nat.Prime 549789370381 := by
  apply lucasList (g := 2) [(2, 2), (3, 2), (5, 1), (31, 1), (98528561, 1)]
  · decide
  · change (2 : ZMod 549789370381) ^ 549789370380 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 549789370381) ^ 274894685190 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (2 : ZMod 549789370381) ^ 183263123460 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (2 : ZMod 549789370381) ^ 109957874076 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_31, ?_⟩
      change (2 : ZMod 549789370381) ^ 17735140980 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_98528561, ?_⟩
      change (2 : ZMod 549789370381) ^ 5580 ≠ 1
      reduce_mod_char
      decide

private theorem prime_15391 : Nat.Prime 15391 := by
  apply lucasList (g := 12) [(2, 1), (3, 4), (5, 1), (19, 1)]
  · decide
  · change (12 : ZMod 15391) ^ 15390 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (12 : ZMod 15391) ^ 7695 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (12 : ZMod 15391) ^ 5130 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (12 : ZMod 15391) ^ 3078 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_19, ?_⟩
      change (12 : ZMod 15391) ^ 810 ≠ 1
      reduce_mod_char
      decide

private theorem prime_92347 : Nat.Prime 92347 := by
  apply lucasList (g := 5) [(2, 1), (3, 1), (15391, 1)]
  · decide
  · change (5 : ZMod 92347) ^ 92346 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (5 : ZMod 92347) ^ 46173 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (5 : ZMod 92347) ^ 30782 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_15391, ?_⟩
      change (5 : ZMod 92347) ^ 6 ≠ 1
      reduce_mod_char
      decide

private theorem prime_53 : Nat.Prime 53 := by norm_num

private theorem prime_529153 : Nat.Prime 529153 := by
  apply lucasList (g := 5) [(2, 8), (3, 1), (13, 1), (53, 1)]
  · decide
  · change (5 : ZMod 529153) ^ 529152 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (5 : ZMod 529153) ^ 264576 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (5 : ZMod 529153) ^ 176384 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_13, ?_⟩
      change (5 : ZMod 529153) ^ 40704 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_53, ?_⟩
      change (5 : ZMod 529153) ^ 9984 ≠ 1
      reduce_mod_char
      decide

private theorem prime_4397912288191 : Nat.Prime 4397912288191 := by
  apply lucasList (g := 3) [(2, 1), (3, 2), (5, 1), (92347, 1), (529153, 1)]
  · decide
  · change (3 : ZMod 4397912288191) ^ 4397912288190 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (3 : ZMod 4397912288191) ^ 2198956144095 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (3 : ZMod 4397912288191) ^ 1465970762730 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (3 : ZMod 4397912288191) ^ 879582457638 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_92347, ?_⟩
      change (3 : ZMod 4397912288191) ^ 47623770 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_529153, ?_⟩
      change (3 : ZMod 4397912288191) ^ 8311230 ≠ 1
      reduce_mod_char
      decide

private theorem prime_97 : Nat.Prime 97 := by norm_num

private theorem prime_4229 : Nat.Prime 4229 := by norm_num

private theorem prime_406110871 : Nat.Prime 406110871 := by
  apply lucasList (g := 3) [(2, 1), (3, 2), (5, 1), (11, 1), (97, 1), (4229, 1)]
  · decide
  · change (3 : ZMod 406110871) ^ 406110870 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (3 : ZMod 406110871) ^ 203055435 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (3 : ZMod 406110871) ^ 135370290 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (3 : ZMod 406110871) ^ 81222174 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_11, ?_⟩
      change (3 : ZMod 406110871) ^ 36919170 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_97, ?_⟩
      change (3 : ZMod 406110871) ^ 4186710 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_4229, ?_⟩
      change (3 : ZMod 406110871) ^ 96030 ≠ 1
      reduce_mod_char
      decide

private theorem prime_4398180732931 : Nat.Prime 4398180732931 := by
  apply lucasList (g := 2) [(2, 1), (3, 1), (5, 1), (19, 2), (406110871, 1)]
  · decide
  · change (2 : ZMod 4398180732931) ^ 4398180732930 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine ⟨prime_2, ?_⟩
      change (2 : ZMod 4398180732931) ^ 2199090366465 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_3, ?_⟩
      change (2 : ZMod 4398180732931) ^ 1466060244310 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_5, ?_⟩
      change (2 : ZMod 4398180732931) ^ 879636146586 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_19, ?_⟩
      change (2 : ZMod 4398180732931) ^ 231483196470 ≠ 1
      reduce_mod_char
      decide
    · refine ⟨prime_406110871, ?_⟩
      change (2 : ZMod 4398180732931) ^ 10830 ≠ 1
      reduce_mod_char
      decide

/-- At each listed dyadic scale the two prime factors meet the independent
interval conditions, and their product with the power of two is primitive weird. -/
theorem certifiedExamples (j : ℕ) (lo : 5 ≤ j) (hi : j ≤ 8) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      Erdos470.PrimitiveWeird (2^(16+3*j)*p*q) := by
  interval_cases j
  · exact ⟨8587836731, 8592032257, prime_8587836731, prime_8592032257,
      primitiveOfCubicWindow 5 0 32 (by decide) (by decide) (by decide) prime_8587836731 prime_8592032257⟩
  · exact ⟨68711086823, 68727866371, prime_68711086823, prime_68727866371,
      primitiveOfCubicWindow 6 1 10 (by decide) (by decide) (by decide) prime_68711086823 prime_68727866371⟩
  · exact ⟨549722256871, 549789370381, prime_549722256871, prime_549789370381,
      primitiveOfCubicWindow 7 6 10 (by decide) (by decide) (by decide) prime_549722256871 prime_549789370381⟩
  · exact ⟨4397912288191, 4398180732931, prime_4397912288191, prime_4398180732931,
      primitiveOfCubicWindow 8 1 30 (by decide) (by decide) (by decide) prime_4397912288191 prime_4398180732931⟩

end PrizeFormalizations.Erdos470

/-- info: 'PrizeFormalizations.Erdos470.infiniteOfPrimeWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.infiniteOfPrimeWindows

/-- info: 'PrizeFormalizations.Erdos470.primitiveOfCubicWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.primitiveOfCubicWindow

/-- info: 'PrizeFormalizations.Erdos470.certifiedExamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos470.certifiedExamples
