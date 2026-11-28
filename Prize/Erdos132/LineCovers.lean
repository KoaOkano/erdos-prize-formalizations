import Mathlib

/-!
# Rare distances on unions of planar lines

For n planar points on m lines, each of the k largest distinct distances occurs
on at most 2 m² k unordered pairs. Consequently n ≥ 2 m² k guarantees k rare
distances for m ≥ 1. Lines may intersect or be parallel.

Lean proof by Koa Okano (@KoaOkano) with OpenAI Codex. The conventions for
counting distances follow the registered Erdős–Pach problem statement by
@YourFriendPollux. See the accompanying README for the argument and references.
-/

open Finset
open scoped Classical

namespace PrizeFormalizations.Erdos132

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Positive distances realized between two different members of A. -/
noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

/-- Number of unordered pairs at a given distance. -/
noncomputable def pairMultiplicity (A : Finset Plane) (d : ℝ) : ℕ :=
  (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2

noncomputable def rareDistances (A : Finset Plane) : Finset ℝ :=
  (lengths A).filter (fun d => 1 ≤ pairMultiplicity A d ∧ pairMultiplicity A d ≤ A.card)

private lemma realizedPair {A : Finset Plane} {d : ℝ} (h : d ∈ lengths A) :
    1 ≤ pairMultiplicity A d := by
  classical
  obtain ⟨⟨x, y⟩, pair, rfl⟩ := mem_image.mp h
  obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp pair
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = dist x y)
  have flips : {(x, y), (y, x)} ⊆ F := by
    apply insert_subset
    · exact mem_filter.mpr ⟨pair, rfl⟩
    · apply singleton_subset_iff.mpr
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy, hx, hxy.symm⟩, dist_comm _ _⟩
  have different : (x, y) ≠ (y, x) := fun eq => hxy (congrArg Prod.fst eq)
  have two : 2 ≤ F.card := by simpa [different] using card_le_card flips
  change 1 ≤ F.card / 2
  omega

/-- All points that maximize distance from at least one center. -/
noncomputable def outside (A : Finset Plane) : Finset Plane :=
  A.filter (fun p => ∃ q : Plane, ∀ z ∈ A, dist z q ≤ dist p q)

noncomputable def peeled (A : Finset Plane) : ℕ → Finset Plane
  | 0 => A
  | t+1 => peeled (A \ outside A) t

private lemma peeled_subset (A : Finset Plane) (t : ℕ) : peeled A t ⊆ A := by
  induction t generalizing A with
  | zero => exact Subset.rfl
  | succ t ih => exact (ih _).trans sdiff_subset

/-- From a point that survives t layers, every center sees at least t strictly
larger distinct radii in the original set. The center need not survive peeling. -/
lemma peeledRank (A : Finset Plane) (t : ℕ) {p : Plane} (hp : p ∈ peeled A t) (q : Plane) :
    t ≤ ((A.image (fun x => dist x q)).filter (fun d => dist p q < d)).card := by
  classical
  induction t generalizing A with
  | zero => omega
  | succ t ih =>
    let R := A \ outside A
    have hpR : p ∈ R := peeled_subset R t hp
    obtain ⟨inside,notOuter⟩ := mem_sdiff.mp hpR
    obtain ⟨w, hw, far⟩ := A.exists_max_image (fun x => dist x q) ⟨p,inside⟩
    have strict : dist p q < dist w q := by
      by_contra! le
      exact notOuter (mem_filter.mpr ⟨inside,q,fun z hz => (far z hz).trans le⟩)
    let T := (R.image (fun x => dist x q)).filter (fun d => dist p q < d)
    have miss : dist w q ∉ T := by
      intro hit
      obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_filter.mp hit).1
      obtain ⟨zA,zOut⟩ := mem_sdiff.mp hz
      exact zOut (mem_filter.mpr ⟨zA,q,fun y hy => (far y hy).trans_eq eq.symm⟩)
    have incl : insert (dist w q) T ⊆
        (A.image (fun x => dist x q)).filter (fun d => dist p q < d) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | old
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨w,hw,rfl⟩,strict⟩
      obtain ⟨hmem, larger⟩ := mem_filter.mp old
      obtain ⟨z,hz,eq⟩ := mem_image.mp hmem
      exact mem_filter.mpr ⟨mem_image.mpr ⟨z,(mem_sdiff.mp hz).1,eq⟩,larger⟩
    have size := card_le_card incl
    rw [card_insert_of_notMem miss] at size
    exact (Nat.succ_le_succ (ih R hp)).trans size

lemma endpointInLayers {A : Finset Plane} {t : ℕ} {p q : Plane} (hp : p ∈ A) (hq : q ∈ A)
    (rank : ((lengths A).filter (fun d => dist p q < d)).card < t) :
    p ∈ A \ peeled A t := by
  classical
  apply mem_sdiff.mpr ⟨hp,?_⟩
  intro deep
  have incl : (A.image (fun z => dist z q)).filter (fun d => dist p q < d) ⊆
      (lengths A).filter (fun d => dist p q < d) := by
    intro d hd
    obtain ⟨rad,greater⟩ := mem_filter.mp hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp rad
    have nz : z ≠ q := by
      intro eq
      subst z
      rw [dist_self] at greater
      exact (not_lt_of_ge dist_nonneg) greater
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(z,q),mem_offDiag.mpr ⟨hz,hq,nz⟩,rfl⟩,greater⟩
  exact (not_le_of_gt rank) ((peeledRank A t deep q).trans (card_le_card incl))

lemma twoCircles (W : Finset Plane) {a b : Plane} (diff : a ≠ b) (r s : ℝ) :
    (W.filter (fun z => dist z a = r ∧ dist z b = s)).card ≤ 2 := by
  classical
  let T := W.filter (fun z => dist z a = r ∧ dist z b = s)
  by_cases small : T.card ≤ 1
  · exact small.trans (by decide)
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge small)
  have inc : T ⊆ {v,w} := by
    intro z hz
    have V := (mem_filter.mp hv).2
    have U := (mem_filter.mp hw).2
    have Z := (mem_filter.mp hz).2
    have dims : Module.finrank ℝ Plane = 2 := by simp
    have cases := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two dims diff ne
      V.1 U.1 Z.1 V.2 U.2 Z.2
    simpa only [mem_insert,mem_singleton] using cases
  exact (card_le_card inc).trans (by simp [ne])

lemma countFromTwoPivots (A : Finset Plane) (two : 2 ≤ A.card) :
    A.card ≤ 2*((lengths A).card+1)^2 := by
  classical
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  let D := insert 0 (lengths A)
  let f := fun z : Plane => (dist z p,dist z q)
  have each {a z : Plane} (ha : a ∈ A) (hz : z ∈ A) : dist z a ∈ D := by
    by_cases eq : z=a
    · simp [D,eq]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(z,a),mem_offDiag.mpr ⟨hz,ha,eq⟩,rfl⟩)
  have cover : A.filter (fun z => f z ∈ D ×ˢ D) = A := by
    exact filter_eq_self.mpr fun z hz => mem_product.mpr ⟨each hp hz,each hq hz⟩
  have fiber (v : ℝ × ℝ) : (A.filter (fun z => f z=v)).card ≤ 2 := by
    apply (card_le_card (monotone_filter_right A (q := fun z => dist z p=v.1 ∧ dist z q=v.2) ?_)).trans
      (twoCircles A ne v.1 v.2)
    intro z _ eq
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  calc
    A.card = ∑ v ∈ D ×ˢ D, (A.filter (fun z => f z=v)).card := by
      rw [sum_card_fiberwise_eq_card_filter,cover]
    _ ≤ ∑ _v ∈ D ×ˢ D, 2 := sum_le_sum fun v _ => fiber v
    _ = 2*(D.card*D.card) := by simp [mul_comm]
    _ ≤ _ := by
      have lim : D.card ≤ (lengths A).card+1 := card_insert_le _ _
      simpa only [pow_two] using Nat.mul_le_mul_left 2 (Nat.mul_le_mul lim lim)

/-- Count length-d incidences on W. Two distinct neighbors determine at
most two possible centers, by intersection of two circles. -/
lemma incidenceBound (W : Finset Plane) (d : ℝ) :
    let e := ((W ×ˢ W).filter (fun pair => dist pair.1 pair.2 = d)).card
    e^2 ≤ W.card*(2*W.card^2+e) := by
  classical
  let N := fun x : Plane => W.filter (fun y => dist x y=d)
  let degree := fun x : Plane => (N x).card
  let e := ((W ×ˢ W).filter (fun pair => dist pair.1 pair.2 = d)).card
  change e^2 ≤ W.card*(2*W.card^2+e)
  have degrees : e = ∑ x ∈ W, degree x := by
    simp only [e,degree,N,card_filter,sum_product]
  have triples (x : Plane) : (N x).offDiag =
      W.offDiag.filter (fun p => dist x p.1 = d ∧ dist x p.2 = d) := by
    ext p
    simp only [N,mem_offDiag,mem_filter]
    tauto
  have two : (∑ x ∈ W, (N x).offDiag.card) ≤ 2*W.card^2 := by
    calc
      _ = ∑ x ∈ W, ∑ p ∈ W.offDiag, if dist x p.1 = d ∧ dist x p.2 = d then 1 else 0 := by
        simp only [triples,card_filter]
      _ = ∑ p ∈ W.offDiag, ∑ x ∈ W, if dist x p.1 = d ∧ dist x p.2 = d then 1 else 0 :=
        sum_comm
      _ ≤ ∑ _p ∈ W.offDiag, 2 := by
        apply sum_le_sum
        intro p hp
        rw [← card_filter]
        exact twoCircles W (mem_offDiag.mp hp).2.2 d d
      _ ≤ 2*W.card^2 := by
        simp only [sum_const,nsmul_eq_mul,Finset.offDiag_card,pow_two]
        calc
          _ ≤ (W.card*W.card)*2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = _ := mul_comm _ _
  have diag (x : Plane) : degree x ^ 2 = (N x).offDiag.card + degree x := by
    rw [Finset.offDiag_card]
    change (N x).card^2 = (N x).card*(N x).card-(N x).card+(N x).card
    rw [pow_two,Nat.sub_add_cancel]
    exact Nat.le_mul_self _
  have squares : (∑ x ∈ W, degree x ^ 2) ≤ 2*W.card^2+e := by
    simp_rw [diag]
    rw [sum_add_distrib,← degrees]
    exact Nat.add_le_add_right two e
  calc
    e^2 = (∑ x ∈ W, degree x)^2 := by rw [degrees]
    _ ≤ W.card*(∑ x ∈ W, degree x^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) W 1 degree
    _ ≤ _ := Nat.mul_le_mul_left _ squares

/-- Any realized distance supported on at most n^(2/3) vertices is rare. -/
lemma localizedDistance {A W : Finset Plane} {d : ℝ} (hit : d ∈ lengths A)
    (within : W ⊆ A) (small : W.card^3 ≤ A.card^2)
    (support : ∀ p ∈ A.offDiag, dist p.1 p.2 = d → p.1 ∈ W ∧ p.2 ∈ W) :
    d ∈ rareDistances A := by
  classical
  have nonempty : 0 < A.card := by
    obtain ⟨p,hp,_⟩ := mem_image.mp hit
    exact card_pos.mpr ⟨p.1,(mem_offDiag.mp hp).1⟩
  let e := ((W ×ˢ W).filter (fun p => dist p.1 p.2=d)).card
  have bound : e ≤ 2*A.card := by
    by_contra! gt
    have larger := Nat.mul_lt_mul_of_pos_right gt (show 0 < e by omega)
    have second := Nat.mul_le_mul_left A.card gt.le
    have third := Nat.mul_le_mul_right e (card_le_card within)
    have incidence : e^2 ≤ W.card*(2*W.card^2+e) := incidenceBound W d
    nlinarith only [larger,second,third,small,incidence]
  have incl : A.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆
      (W ×ˢ W).filter (fun p => dist p.1 p.2=d) := by
    intro p hp
    obtain ⟨pair,equal⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr (support p pair equal),equal⟩
  have pairs := (card_le_card incl).trans bound
  refine mem_filter.mpr ⟨hit,realizedPair hit,?_⟩
  change (A.offDiag.filter (fun p => dist p.1 p.2=d)).card / 2 ≤ A.card
  omega

private lemma topMembers (S : Finset ℝ) (k : ℕ) (enough : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ d ∈ T, (S.filter (d < ·)).card < k := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have pos : 0 < S.card := by omega
    let largest := S.max' (card_pos.mp pos)
    have inS : largest ∈ S := S.max'_mem _
    have smaller : k ≤ (S.erase largest).card := by rw [card_erase_of_mem inS]; omega
    obtain ⟨U,sub,size,rank⟩ := ih (S.erase largest) smaller
    have fresh : largest ∉ U := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert largest U, insert_subset inS (sub.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, size]
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · have none : S.filter (largest < ·) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨inside,gt⟩ := mem_filter.mp hy
          exact (not_lt_of_ge (S.le_max' y inside)) gt
        simp [none]
      · have cover : S.filter (d < ·) ⊆ insert largest ((S.erase largest).filter (d < ·)) := by
          intro y hy
          obtain ⟨inside,gt⟩ := mem_filter.mp hy
          by_cases eq : y = largest
          · exact mem_insert.mpr (Or.inl eq)
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,inside⟩,gt⟩)
        have upper := (card_le_card cover).trans (card_insert_le _ _)
        have old := rank d hd
        omega

/-- If the outermost k layers are sufficiently small, all of the k largest
distinct distances have unordered multiplicity at most the total point count. -/
theorem layerRare (A : Finset Plane) (k : ℕ) (enough : k ≤ (lengths A).card)
    (thin : (A \ peeled A k).card ^ 3 ≤ A.card ^ 2) : k ≤ (rareDistances A).card := by
  classical
  obtain ⟨T,sub,size,rank⟩ := topMembers (lengths A) k enough
  rw [← size]
  apply card_le_card
  intro d hd
  apply localizedDistance (sub hd) sdiff_subset thin
  intro p hp eq
  obtain ⟨a,b,_⟩ := mem_offDiag.mp hp
  have actual := rank d hd
  exact ⟨endpointInLayers a b (by simpa only [eq] using actual),
    endpointInLayers b a (by simpa only [dist_comm p.2 p.1,eq] using actual)⟩

/-! ## Point sets covered by a finite family of lines -/

private lemma fewOnLine (T : Finset Plane) (line : Collinear ℝ (T : Set Plane))
    (extreme : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ Sbtw ℝ a b c) : T.card ≤ 2 := by
  by_contra! big
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp big
  have triple : Collinear ℝ ({a,b,c} : Set Plane) := by
    apply Collinear.subset _ line
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  rcases triple.wbtw_or_wbtw_or_wbtw with mid | mid | mid
  · exact extreme a ha b hb c hc ⟨mid,ab.symm,bc⟩
  · exact extreme b hb c hc a ha ⟨mid,bc.symm,ac.symm⟩
  · exact extreme c hc a ha b hb ⟨mid,ac,ab⟩

private lemma coverCard (W : Finset Plane) (C : Finset (Finset Plane))
    (covered : W ⊆ C.biUnion id) (two : ∀ L ∈ C, (W ∩ L).card ≤ 2) :
    W.card ≤ 2*C.card := by
  classical
  have sub : W ⊆ C.biUnion (fun L => W ∩ L) := by
    intro z hz
    obtain ⟨L,hL,hzL⟩ := mem_biUnion.mp (covered hz)
    exact mem_biUnion.mpr ⟨L,hL,mem_inter.mpr ⟨hz,hzL⟩⟩
  calc
    W.card ≤ (C.biUnion (fun L => W ∩ L)).card := card_le_card sub
    _ ≤ ∑ L ∈ C, (W ∩ L).card := card_biUnion_le
    _ ≤ ∑ _L ∈ C, 2 := sum_le_sum two
    _ = 2*C.card := by simp [Nat.mul_comm]

private lemma subline (W L : Finset Plane) (line : Collinear ℝ (L : Set Plane)) :
    Collinear ℝ ((W ∩ L : Finset Plane) : Set Plane) := by
  exact Collinear.subset (fun _ h => (mem_inter.mp h).2) line

private lemma outsideCover (A : Finset Plane) (C : Finset (Finset Plane))
    (covered : A ⊆ C.biUnion id) (lines : ∀ L ∈ C, Collinear ℝ (L : Set Plane)) :
    (outside A).card ≤ 2*C.card := by
  classical
  apply coverCard _ C ((filter_subset _ _).trans covered)
  intro L hL
  apply fewOnLine _ (subline _ L (lines L hL))
  intro a ha b hb c hc mid
  obtain ⟨_,q,farthest⟩ := mem_filter.mp (mem_inter.mp hb).1
  have haA := (mem_filter.mp (mem_inter.mp ha).1).1
  have hcA := (mem_filter.mp (mem_inter.mp hc).1).1
  exact (not_lt_of_ge (max_le (farthest a haA) (farthest c hcA))) (mid.dist_lt_max_dist q)

private lemma layersCover (A : Finset Plane) (C : Finset (Finset Plane))
    (covered : A ⊆ C.biUnion id) (lines : ∀ L ∈ C, Collinear ℝ (L : Set Plane)) (k : ℕ) :
    (A \ peeled A k).card ≤ 2*C.card*k := by
  classical
  induction k generalizing A with
  | zero => simp [peeled]
  | succ k ih =>
    let B := A \ outside A
    have sub : A \ peeled A (k+1) ⊆ outside A ∪ (B \ peeled B k) := by
      intro z hz
      obtain ⟨ha,deep⟩ := mem_sdiff.mp hz
      by_cases outer : z ∈ outside A
      · exact mem_union_left _ outer
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,outer⟩,deep⟩)
    have old := ih B (sdiff_subset.trans covered)
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ (outside A).card + (B \ peeled B k).card := card_union_le _ _
      _ ≤ 2*C.card + 2*C.card*k := Nat.add_le_add (outsideCover A C covered lines) old
      _ = _ := by ring

private lemma neighborsCover (A : Finset Plane) (C : Finset (Finset Plane))
    (covered : A ⊆ C.biUnion id) (lines : ∀ L ∈ C, Collinear ℝ (L : Set Plane))
    (q : Plane) (d : ℝ) : (A.filter (fun p => dist p q = d)).card ≤ 2*C.card := by
  classical
  apply coverCard _ C ((filter_subset _ _).trans covered)
  intro L hL
  apply fewOnLine _ (subline _ L (lines L hL))
  intro a ha b hb c hc mid
  have strict := mid.dist_lt_max_dist q
  rw [(mem_filter.mp (mem_inter.mp ha).1).2,(mem_filter.mp (mem_inter.mp hb).1).2,
    (mem_filter.mp (mem_inter.mp hc).1).2,max_self] at strict
  exact (lt_irrefl d) strict

private lemma distinctCover (A : Finset Plane) (C : Finset (Finset Plane))
    (covered : A ⊆ C.biUnion id) (lines : ∀ L ∈ C, Collinear ℝ (L : Set Plane))
    (ne : A.Nonempty) : A.card - 1 ≤ (lengths A).card * (2*C.card) := by
  classical
  obtain ⟨p,hp⟩ := ne
  let B := A.erase p
  have hit : B.filter (fun z => dist z p ∈ lengths A) = B := by
    apply filter_eq_self.mpr
    intro z hz
    obtain ⟨diff,inside⟩ := mem_erase.mp hz
    exact mem_image.mpr ⟨(z,p),mem_offDiag.mpr ⟨inside,hp,diff⟩,rfl⟩
  calc
    A.card - 1 = B.card := (card_erase_of_mem hp).symm
    _ = ∑ d ∈ lengths A, (B.filter (fun z => dist z p = d)).card := by
      rw [sum_card_fiberwise_eq_card_filter,hit]
    _ ≤ ∑ _d ∈ lengths A, 2*C.card := sum_le_sum fun d _ =>
      neighborsCover B C ((erase_subset _ _).trans covered) lines p d
    _ = _ := by simp

/-- If the n points lie on m lines, each of their k largest distinct distances
occurs in at most 2 m² k unordered pairs. The lines can have arbitrary directions. -/
theorem topMultiplicityCover (A : Finset Plane) (C : Finset (Finset Plane))
    (covered : A ⊆ C.biUnion id) (lines : ∀ L ∈ C, Collinear ℝ (L : Set Plane))
    (k : ℕ) (d : ℝ) (rank : ((lengths A).filter (d < ·)).card < k) :
    pairMultiplicity A d ≤ 2*C.card^2*k := by
  classical
  let W := A \ peeled A k
  let G := (W ×ˢ A).filter (fun p => dist p.2 p.1 = d)
  have incl : A.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆ G := by
    intro p hp
    obtain ⟨pair,eq⟩ := mem_filter.mp hp
    obtain ⟨a,b,_⟩ := mem_offDiag.mp pair
    exact mem_filter.mpr ⟨mem_product.mpr ⟨endpointInLayers a b (by simpa only [eq] using rank),b⟩,
      (dist_comm _ _).trans eq⟩
  have counted : G.card ≤ 2 * (2*C.card^2*k) := by
    calc
      G.card = ∑ x ∈ W, (A.filter (fun z => dist z x = d)).card := by
        simp only [G,card_filter,sum_product]
      _ ≤ ∑ _x ∈ W, 2*C.card := sum_le_sum fun x _ => neighborsCover A C covered lines x d
      _ = W.card * (2*C.card) := by simp
      _ ≤ (2*C.card*k) * (2*C.card) := Nat.mul_le_mul_right _ (layersCover A C covered lines k)
      _ = _ := by ring
  have twice := (card_le_card incl).trans counted
  change (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2 ≤ 2*C.card^2*k
  omega

/-- A cover by m ≥ 1 collinear pieces forces at least k rare distances when
the point count reaches 2 m² k. -/
theorem lineCoverRare (A : Finset Plane) (C : Finset (Finset Plane)) (nonempty : C.Nonempty)
    (covered : A ⊆ C.biUnion id) (lines : ∀ L ∈ C, Collinear ℝ (L : Set Plane))
    (k : ℕ) (many : 2*C.card^2*k ≤ A.card) : k ≤ (rareDistances A).card := by
  classical
  rcases k with _ | t
  · exact Nat.zero_le _
  have pos : 0 < C.card := card_pos.mpr nonempty
  have ne : A.Nonempty := card_pos.mp ((Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos pos 2))
    (Nat.succ_pos t)).trans_le many)
  have enough : t+1 ≤ (lengths A).card := by
    by_contra! few
    have h := distinctCover A C covered lines ne
    have weak := Nat.mul_le_mul_right (2*C.card) (show (lengths A).card ≤ t by omega)
    have sq : C.card ≤ C.card^2 := by simpa [pow_two] using Nat.le_mul_self C.card
    have lower := (Nat.mul_le_mul_right (t+1) (Nat.mul_le_mul_left 2 sq)).trans many
    rw [Nat.mul_succ, Nat.mul_comm (2*C.card) t] at lower
    omega
  obtain ⟨T,sub,size,rank⟩ := topMembers (lengths A) (t+1) enough
  rw [← size]
  apply card_le_card
  intro d hd
  refine mem_filter.mpr ⟨sub hd,realizedPair (sub hd),?_⟩
  exact (topMultiplicityCover A C covered lines _ d (rank d hd)).trans many

end PrizeFormalizations.Erdos132

/-! The exact axiom reports are also checked by the compiler. -/

/-- info: 'PrizeFormalizations.Erdos132.lineCoverRare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.lineCoverRare

/-- info: 'PrizeFormalizations.Erdos132.topMultiplicityCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.topMultiplicityCover

/-- info: 'PrizeFormalizations.Erdos132.layerRare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PrizeFormalizations.Erdos132.layerRare
