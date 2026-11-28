import Prize.Erdos132.SevenPolynomials

/-! # Squared distances and the Gram identity in the Euclidean plane -/

namespace PrizeFormalizations.Erdos132.Seven

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Palette where
  low : ℝ
  mid : ℝ
  high : ℝ
  pos : 0 < low
  ltMid : low < mid
  ltHigh : mid < high

namespace Palette

noncomputable def gapS (P : Palette) : ℝ := (P.mid^2-P.low^2)/P.low^2
noncomputable def gapT (P : Palette) : ℝ := (P.high^2-P.mid^2)/P.low^2

noncomputable def color (P : Palette) (d : ℝ) : ℕ := if d=P.low then 0 else if d=P.mid then 1 else 2

def radius (P : Palette) (c : Fin 3) : ℝ := if c.val=0 then P.low else if c.val=1 then P.mid else P.high

def contains (P : Palette) (d : ℝ) : Prop := d = P.low ∨ d = P.mid ∨ d = P.high

theorem gaps_pos (P : Palette) : 0 < P.gapS ∧ 0 < P.gapT := by
  have hm := P.pos.trans P.ltMid
  have h₁ : P.low^2 < P.mid^2 := by
    nlinarith only [mul_pos (sub_pos.mpr P.ltMid) (add_pos hm P.pos)]
  have h₂ : P.mid^2 < P.high^2 := by
    nlinarith only [mul_pos (sub_pos.mpr P.ltHigh) (add_pos (hm.trans P.ltHigh) hm)]
  exact ⟨div_pos (sub_pos.mpr h₁) (sq_pos_of_pos P.pos),div_pos (sub_pos.mpr h₂) (sq_pos_of_pos P.pos)⟩

theorem color_lt (P : Palette) (d : ℝ) : P.color d < 3 := by unfold color; split_ifs <;> decide

theorem radius_pos (P : Palette) (c : Fin 3) : 0 < P.radius c := by
  unfold radius
  split_ifs <;> first | exact P.pos | exact P.pos.trans P.ltMid | exact (P.pos.trans P.ltMid).trans P.ltHigh

theorem radius_injective (P : Palette) : Function.Injective P.radius := by
  intro a b eq
  fin_cases a <;> fin_cases b <;> norm_num [radius] at eq ⊢ <;>
    rcases P with ⟨low,mid,high,_,_,_⟩ <;> simp_all <;> linarith

theorem color_radius (P : Palette) (c : Fin 3) : P.color (P.radius c) = c.val := by
  have h₁ := P.ltMid.ne'
  have h₂ := P.ltHigh.ne'
  have h₃ := (P.ltMid.trans P.ltHigh).ne'
  fin_cases c <;> simp [color,radius,h₁,h₂,h₃]

theorem color_eq {P : Palette} {d : ℝ} (inside : P.contains d) (c : Fin 3) :
    P.color d = c.val ↔ d = P.radius c := by
  have someRadius : ∃ j : Fin 3, d = P.radius j := by
    rcases inside with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j,rfl⟩ := someRadius
  rw [P.color_radius]
  exact ⟨fun e => congrArg _ (Fin.ext e),fun e => congrArg Fin.val (P.radius_injective e)⟩

theorem normalized (P : Palette) {d : ℝ} (inside : P.contains d) :
    d^2/P.low^2 = squaredLength P.gapS P.gapT (P.color d) := by
  have h₁ := P.ltMid.ne'
  have h₂ := P.ltHigh.ne'
  have h₃ := (P.ltMid.trans P.ltHigh).ne'
  have nz := P.pos.ne'
  rcases inside with rfl | rfl | rfl <;> simp [color,squaredLength,h₁,h₂,h₃,gapS,gapT,nz] <;>
    field_simp <;> ring

end Palette

theorem planarGram (o a b c : Plane) (scale : ℝ) :
    gramValue (dist o a^2/scale) (dist o b^2/scale) (dist a b^2/scale)
      (dist o c^2/scale) (dist a c^2/scale) (dist b c^2/scale) = 0 := by
  simp only [gramValue,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs,div_eq_mul_inv]
  ring

end PrizeFormalizations.Erdos132.Seven
