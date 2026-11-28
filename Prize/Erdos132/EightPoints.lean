import Prize.Erdos132.SevenPoints

/-! # Eight planar points have at least two rare distances

If only one length were rare, the 28 pairs would split as 1, 9, 9, 9.
Deleting either endpoint of the exceptional pair gives a seven-point graph
which is regular in every colour. Comparing the two graphs places the six
common points on one perpendicular bisector. -/

open Finset OMA.S_erdos_132
open scoped Classical

namespace PrizeFormalizations.Erdos132.Seven

private theorem radius_of_contains {P : Palette} {d : ℝ} (inside : P.contains d) :
    ∃ c : Fin 3, d = P.radius c := by
  rcases inside with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

private theorem extension (facts : ThreeDistanceFacts) (B : Finset Plane) (size : B.card = 6) (P : Palette) {x y : Plane}
    (xf : x ∉ B) (yf : y ∉ B)
    (ix : ∀ a ∈ insert x B, ∀ b ∈ insert x B, a ≠ b → P.contains (dist a b))
    (iy : ∀ a ∈ insert y B, ∀ b ∈ insert y B, a ≠ b → P.contains (dist a b))
    (cx : ∀ c, pairMultiplicity (insert x B) (P.radius c) ≤ 9)
    (cy : ∀ c, pairMultiplicity (insert y B) (P.radius c) ≤ 9) : x = y := by
  classical
  by_contra xy
  have equidistant (o : Plane) (ho : o ∈ B) : dist o x = dist o y := by
    have ox : o ≠ x := fun h => xf (h ▸ ho)
    obtain ⟨c,hx⟩ := radius_of_contains (ix o (mem_insert_of_mem ho) x (mem_insert_self ..) ox)
    have dx := sevenDegreesOfCounts facts (insert x B) (by simp [xf,size]) P ix cx o (mem_insert_of_mem ho) c
    have dy := sevenDegreesOfCounts facts (insert y B) (by simp [yf,size]) P iy cy o (mem_insert_of_mem ho) c
    by_cases hy : dist o y = P.radius c
    · exact hx.trans hy.symm
    · simp [filter_insert,hx,hy,xf] at dx dy
      omega
  have line : Collinear ℝ (B : Set Plane) := (TwoDistances.bisectorCollinear xy).subset
    (fun o ho => AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (equidistant o ho))
  have lower := TwoDistances.collinearLengths B line
  let possible := (univ : Finset (Fin 3)).image P.radius
  have sub : distances B ⊆ possible := by
    intro d hd
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp edge
    obtain ⟨c,eq⟩ := radius_of_contains (ix a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) ab)
    exact mem_image.mpr ⟨c,mem_univ _,eq.symm⟩
  have upper : (distances B).card ≤ 3 := (card_le_card sub).trans (by
    simpa [possible] using card_image_le (f := P.radius) (s := (univ : Finset (Fin 3))))
  change B.card-1 ≤ (distances B).card at lower
  omega

private theorem multiplicity_mono {A B : Finset Plane} (sub : B ⊆ A) (d : ℝ) :
    pairMultiplicity B d ≤ pairMultiplicity A d := by
  apply Nat.div_le_div_right
  apply card_le_card
  intro q hq
  obtain ⟨edge,hd⟩ := mem_filter.mp hq
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp edge
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub ha,sub hb,ne⟩,hd⟩

theorem eightPointsOfCounts (facts : ThreeDistanceFacts) (A : Finset Plane) (size : A.card = 8) : 2 ≤ (rareDistances A).card := by
  classical
  by_contra! bad
  let f (q : Plane × Plane) := dist q.1 q.2
  let D := distances A
  have tally := OMA.R_erdos_132_R1.distinct_lt_half_add_rare A (by omega)
  change D.card < A.card/2 + (rareDistances A).card at tally
  have four := fourDistancesOfEightOfCounts facts A size
  change 4 ≤ D.card at four
  have sizeD : D.card = 4 := by omega
  have one : (rareDistances A).card = 1 := by omega
  obtain ⟨s,single⟩ := card_eq_one.mp one
  have sRare : s ∈ rareDistances A := by simp [single]
  have sD : s ∈ D := (mem_filter.mp sRare).1
  have three : (D.erase s).card = 3 := by rw [card_erase_of_mem sD,sizeD]
  obtain ⟨r,t,u,rt,ru,tu,other⟩ := card_eq_three.mp three
  have er : r ∈ D.erase s := by simp [other]
  have et : t ∈ D.erase s := by simp [other]
  have eu : u ∈ D.erase s := by simp [other]
  obtain ⟨rs,rD⟩ := mem_erase.mp er
  obtain ⟨ts,tD⟩ := mem_erase.mp et
  obtain ⟨us,uD⟩ := mem_erase.mp eu
  have all : D = {s,r,t,u} := by rw [← other,insert_erase sD]
  let num (d : ℝ) := (A.offDiag.filter (fun q => f q = d)).card
  have heavy {d : ℝ} (hit : d ∈ D) (ne : d ≠ s) : 18 ≤ num d := by
    have large : A.card < pairMultiplicity A d := by
      by_contra! small
      have yes : d ∈ rareDistances A := mem_filter.mpr
        ⟨hit,OMA.R_erdos_132_R1.multiplicity_pos hit,small⟩
      simp [single,ne] at yes
    change A.card < num d/2 at large
    omega
  have hr := heavy rD rs
  have ht := heavy tD ts
  have hu := heavy uD us
  have pos := OMA.R_erdos_132_R1.multiplicity_pos sD
  change 0 < num s/2 at pos
  have total : ∑ d ∈ D, num d = 56 := by
    change ∑ d ∈ A.offDiag.image f, (A.offDiag.filter (fun q => f q = d)).card = 56
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun q h => mem_image_of_mem f h)]
    simp [offDiag_card,size]
  rw [all] at total
  simp [rs.symm,ts.symm,us.symm,rt,ru,tu] at total
  have small : num s = 2 := by omega
  have bounded {d : ℝ} (hd : d ∈ D.erase s) : pairMultiplicity A d ≤ 9 := by
    change num d/2 ≤ 9
    simp only [other,mem_insert,mem_singleton] at hd
    rcases hd with h|h|h <;> rw [h] <;> omega
  obtain ⟨⟨x,y⟩,edge,eq⟩ := mem_image.mp sD
  obtain ⟨xA,yA,xy⟩ := mem_offDiag.mp edge
  have flipped : f (y,x) = s := (dist_comm y x).trans eq
  have pairSet : ({(x,y),(y,x)} : Finset (Plane × Plane)) ⊆ A.offDiag.filter (fun q => f q = s) :=
    insert_subset (mem_filter.mpr ⟨edge,eq⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_offDiag.mpr ⟨yA,xA,xy.symm⟩,flipped⟩))
  have diff : (x,y) ≠ (y,x) := fun h => xy (congrArg Prod.fst h)
  have onlyPair := eq_of_subset_of_card_le pairSet (by simpa [num,diff] using small.le)
  obtain ⟨P,palette⟩ := threeRadii (D.erase s) three (fun _ h => positive_distance (mem_erase.mp h).2)
  have otherDist (a b : Plane) (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
      (noxy : (a,b) ≠ (x,y)) (noyx : (a,b) ≠ (y,x)) : P.contains (dist a b) := by
    have edge : (a,b) ∈ A.offDiag := mem_offDiag.mpr ⟨ha,hb,ab⟩
    apply (palette _).mpr
    apply mem_erase.mpr
    refine ⟨?_,distance_mem ha hb ab⟩
    intro hd
    have here : (a,b) ∈ A.offDiag.filter (fun q => f q = s) := mem_filter.mpr ⟨edge,hd⟩
    rw [← onlyPair] at here
    simp [noxy,noyx] at here
  let B := (A.erase x).erase y
  have xf : x ∉ B := by simp [B]
  have yf : y ∉ B := by simp [B]
  have six : B.card = 6 := by
    have ymem : y ∈ A.erase x := mem_erase.mpr ⟨xy.symm,yA⟩
    simp [B,card_erase_of_mem ymem,card_erase_of_mem xA,size]
  have subB : B ⊆ A := fun z hz => (mem_erase.mp (mem_erase.mp hz).2).2
  have subX : insert x B ⊆ A := insert_subset xA subB
  have subY : insert y B ⊆ A := insert_subset yA subB
  apply xy (extension facts B six P xf yf ?_ ?_ ?_ ?_)
  · intro a ha b hb ab
    have free : y ∉ insert x B := by simp [xy.symm,yf]
    exact otherDist a b (subX ha) (subX hb) ab
      (fun eq => free ((show b = y from congrArg Prod.snd eq) ▸ hb))
      (fun eq => free ((show a = y from congrArg Prod.fst eq) ▸ ha))
  · intro a ha b hb ab
    have free : x ∉ insert y B := by simp [xy,xf]
    exact otherDist a b (subY ha) (subY hb) ab
      (fun eq => free ((show a = x from congrArg Prod.fst eq) ▸ ha))
      (fun eq => free ((show b = x from congrArg Prod.snd eq) ▸ hb))
  · exact fun c => (multiplicity_mono subX _).trans (bounded ((palette _).mp (P.contains_radius c)))
  · exact fun c => (multiplicity_mono subY _).trans (bounded ((palette _).mp (P.contains_radius c)))

end PrizeFormalizations.Erdos132.Seven
