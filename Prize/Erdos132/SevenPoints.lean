import Prize.Erdos132.SevenCounts
import Prize.Erdos132.SmallSets

/-! # Rare distances of seven planar points and a bound on three-distance sets

The three-distance bound is classical. Paul Erdős and Peter Fishburn classify
the extremal seven-point sets in *Maximum planar sets that determine k distances*
(1996). The finite certificate here needs only necessary Gram identities.
Lean formalization by Koa Okano with OpenAI Codex. -/

open Finset OMA.S_erdos_132
open scoped Classical

namespace PrizeFormalizations.Erdos132.Seven

noncomputable def distances (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

theorem distance_mem {A : Finset Plane} {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) :
    dist a b ∈ distances A := by
  change dist a b ∈ A.offDiag.image (fun p : Plane × Plane => dist p.1 p.2)
  exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ab⟩,rfl⟩

theorem positive_distance {A : Finset Plane} {d : ℝ} (hd : d ∈ distances A) : 0 < d := by
  obtain ⟨⟨a,b⟩,hit,rfl⟩ := mem_image.mp hd
  exact dist_pos.mpr (mem_offDiag.mp hit).2.2

theorem Palette.contains_radius (P : Palette) (c : Fin 3) : P.contains (P.radius c) := by
  fin_cases c <;> simp [Palette.contains,Palette.radius]

/-- The only finite colouring facts needed for the remaining geometric argument. -/
structure ThreeDistanceFacts : Prop where
  seven : ∀ (A : Finset Plane) (P : Palette) (G : Drawing A 7 P),
    2 ≤ rareCount G.code 7 ∧ ((∀ c : Fin 3, frequency G.code 7 c.val ≤ 9) →
      ∀ a : Fin 7, ∀ c : Fin 3, vertexDegree G.code 7 a.val c.val = 2)
  eight : ∀ (A : Finset Plane) (P : Palette), Drawing A 8 P → False

theorem sevenPointsOfCounts (facts : ThreeDistanceFacts) (A : Finset Plane) (size : A.card = 7) : 2 ≤ (rareDistances A).card := by
  classical
  by_contra! bad
  have tally := OMA.R_erdos_132_R1.distinct_lt_half_add_rare A (by omega)
  change (distances A).card < A.card / 2 + (rareDistances A).card at tally
  have wide : 2 < (distances A).card := by
    by_contra! few
    have five := (TwoDistances.twoDistanceSet A (by omega) few).1
    omega
  have three : (distances A).card = 3 := by omega
  obtain ⟨P,colors⟩ := threeRadii (distances A) three (fun _ => positive_distance)
  obtain ⟨G⟩ := existsDrawing A size (by decide) (by decide) P
    (fun _ ha _ hb ab => (colors _).mpr (distance_mem ha hb ab))
  have num := (facts.seven A P G).1
  have push := G.rare_le size (fun c => (colors _).mp (P.contains_radius c))
  omega

/-- For seven points with three available lengths occurring at most nine
times each, every vertex has exactly two neighbours at each length. -/
theorem sevenDegreesOfCounts (facts : ThreeDistanceFacts) (A : Finset Plane) (size : A.card = 7) (P : Palette)
    (inside : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → P.contains (dist a b))
    (counts : ∀ c : Fin 3, pairMultiplicity A (P.radius c) ≤ 9)
    (o : Plane) (ho : o ∈ A) (c : Fin 3) :
    (A.filter (fun b => dist o b = P.radius c)).card = 2 := by
  classical
  obtain ⟨G⟩ := existsDrawing A size (by decide) (by decide) P inside
  have regular := (facts.seven A P G).2
    (fun i => (G.frequency_eq i) ▸ counts i)
  obtain ⟨i,eq⟩ := G.lab.surjective ⟨o,ho⟩
  have vertex := (G.degree_eq i c).symm.trans (regular i c)
  simpa only [eq] using vertex

theorem fourDistancesOfEightOfCounts (facts : ThreeDistanceFacts) (A : Finset Plane) (size : A.card = 8) : 4 ≤ (distances A).card := by
  classical
  by_contra! small
  have wide : 2 < (distances A).card := by
    by_contra! few
    have five := (TwoDistances.twoDistanceSet A (by omega) few).1
    omega
  have three : (distances A).card = 3 := by omega
  obtain ⟨P,colors⟩ := threeRadii (distances A) three (fun _ => positive_distance)
  obtain ⟨G⟩ := existsDrawing A size (by decide) (by decide) P
    (fun _ ha _ hb ab => (colors _).mpr (distance_mem ha hb ab))
  exact facts.eight A P G

end PrizeFormalizations.Erdos132.Seven
