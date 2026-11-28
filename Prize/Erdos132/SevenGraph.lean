import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

/-! # Edges and multiplicities of a labelled three-colour graph -/

namespace PrizeFormalizations.Erdos132.Seven

abbrev Edge := ℕ × ℕ

def pairs (n : ℕ) : List Edge :=
  (List.range n).flatMap (fun j => (List.range j).map (fun i => (i,j)))

theorem mem_pairs {e : Edge} {n : ℕ} : e ∈ pairs n ↔ e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨a,b⟩ := e
  simp [pairs,List.mem_flatMap,and_comm]

def edgeIndex (i j : ℕ) := j*(j-1)/2+i
def edgeCount (n : ℕ) := n*(n-1)/2
def edgeDigit (g k : ℕ) := g/4^k%4
def edgeColor (g i j : ℕ) := edgeDigit g (edgeIndex i j)

def quadCode (g a b i j : ℕ) : ℕ :=
  edgeColor g a b + 3*(edgeColor g a i + 3*(edgeColor g b i
    + 3*(edgeColor g a j + 3*(edgeColor g b j + 3*edgeColor g i j))))

def anchorKey (g j : ℕ) : ℕ := edgeColor g 0 j + 3*edgeColor g 1 j

def boundedColors (g n : ℕ) : Prop := ∀ i j : ℕ, i < j → j < n → edgeColor g i j < 3

def sortedAnchors (g n : ℕ) : Prop :=
  ∀ j : ℕ, 3 ≤ j → j < n → anchorKey g (j-1) ≤ anchorKey g j

def unorderedColor (g a b : ℕ) := edgeColor g (min a b) (max a b)

def frequency (g n c : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 ≠ e.2 ∧ unorderedColor g e.1.val e.2.val = c)).card / 2

def vertexDegree (g n v c : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : Fin n => v ≠ b.val ∧ unorderedColor g v b.val = c)).card

def rareCount (g n : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin 3 => 1 ≤ frequency g n c.val ∧ frequency g n c.val ≤ n)).card

end PrizeFormalizations.Erdos132.Seven
