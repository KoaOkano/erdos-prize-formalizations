import Prize.Erdos132.SevenDrawing
import OMAStatements.S_erdos_132

/-! # Edges of the labelled graph count the registry's unordered pairs -/

open Finset OMA.S_erdos_132
open scoped Classical

namespace PrizeFormalizations.Erdos132.Seven

namespace Drawing

variable {A : Finset Plane} {n : ℕ} {P : Palette} (G : Drawing A n P)

theorem point_injective : Function.Injective (fun i : Fin n => (G.lab i).val) :=
  Subtype.val_injective.comp G.lab.injective

theorem frequency_eq (c : Fin 3) : frequency G.code n c.val = pairMultiplicity A (P.radius c) := by
  classical
  unfold frequency pairMultiplicity
  congr 1
  let point (i : Fin n) := (G.lab i).val
  have inj : Function.Injective point := G.point_injective
  apply card_bij (fun (e : Fin n × Fin n) _ => (point e.1,point e.2))
  · rintro ⟨i,j⟩ h
    obtain ⟨_,different,hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(G.lab i).property,(G.lab j).property,
      fun eq => different (inj eq)⟩,(G.distance i j different c).mp hc⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ eq
    exact Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  · rintro ⟨x,y⟩ h
    obtain ⟨mem,hd⟩ := mem_filter.mp h
    obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp mem
    obtain ⟨i,hi⟩ := G.lab.surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := G.lab.surjective ⟨y,hy⟩
    have xi : point i = x := congrArg Subtype.val hi
    have yj : point j = y := congrArg Subtype.val hj
    have different : i ≠ j := fun eq => xy (xi.symm.trans ((congrArg point eq).trans yj))
    refine ⟨(i,j),mem_filter.mpr ⟨mem_univ _,different,(G.distance i j different c).mpr ?_⟩,
      Prod.ext xi yj⟩
    change dist (point i) (point j) = _
    simpa only [xi,yj] using hd

theorem degree_eq (i : Fin n) (c : Fin 3) :
    vertexDegree G.code n i.val c.val = (A.filter (fun p => dist (G.lab i).val p = P.radius c)).card := by
  classical
  unfold vertexDegree
  let point (j : Fin n) := (G.lab j).val
  apply card_bij (fun (j : Fin n) _ => point j)
  · intro j h
    obtain ⟨_,different,hc⟩ := mem_filter.mp h
    have ne : i ≠ j := fun eq => different (congrArg Fin.val eq)
    exact mem_filter.mpr ⟨(G.lab j).property,(G.distance i j ne c).mp hc⟩
  · exact fun _ _ _ _ eq => G.point_injective eq
  · intro p hp
    obtain ⟨pA,hd⟩ := mem_filter.mp hp
    obtain ⟨j,hj⟩ := G.lab.surjective ⟨p,pA⟩
    have eq : point j = p := congrArg Subtype.val hj
    have dist_eq : dist (point i) (point j) = P.radius c := by rw [eq]; exact hd
    have different : i ≠ j := by
      rintro rfl
      rw [dist_self] at dist_eq
      exact (P.radius_pos c).ne' dist_eq.symm
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun h => different (Fin.ext h),
      (G.distance i j different c).mpr dist_eq⟩,eq⟩

theorem rare_le (size : A.card=n)
    (present : ∀ c, P.radius c ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    rareCount G.code n ≤ (rareDistances A).card := by
  classical
  apply card_le_card_of_injOn P.radius _ P.radius_injective.injOn
  intro c hc
  obtain ⟨_,positive,small⟩ := mem_filter.mp hc
  rw [G.frequency_eq] at positive small
  exact mem_filter.mpr ⟨present c,positive,size ▸ small⟩

end Drawing
end PrizeFormalizations.Erdos132.Seven
