import BtcLean.Impl.ISA.RV64.LoopFreedKept

/-!
  # The changes of btcd's loop for a long witness on RV64

  The loop writes its own words. For a witness that does not fit in the table of the main stack,
  verifyWitnessProgram takes another table, and then the loop writes the header of the stack too.

  Checked claims:
  * These facts survive the run of a script.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Script (Context)

/-- The header of the main stack, if a witness with `size` items may need another table. -/
def headWords (pl : Place) (size : Nat) : List (Word × Nat) :=
  if size ≤ 1001 then [] else [(pl.vm + 288, 24)]

/-- The loop may write the ranges `ex` besides its own words: none, or the header of the main stack.
In the second case the other premises do not depend on this header. -/
def Widens (j : Job) (w : Turn) (ex : List (Word × Nat)) : Prop :=
  ex = [] ∨ ex = [(j.pl.vm + 288, 24)] ∧ Freed j w

variable {j : Job} {w w' : Turn} {m heap : Memory} {cost size : Nat} {ex : List (Word × Nat)}

/-- A witness that may need another table comes with these premises. -/
theorem widens_of (F : 1001 < size → Freed j w) : Widens j w (headWords j.pl size) := by
  unfold headWords
  split
  · exact .inl rfl
  · exact .inr ⟨rfl, F (by omega)⟩

/-- They are there for such a witness. -/
theorem Widens.freed (h : Widens j w (headWords j.pl size)) (many : 1001 < size) : Freed j w :=
  h.elim (fun none => by simp [headWords, Nat.not_le.mpr many] at none) And.right

/-- The facts hold for more inputs. -/
theorem Widens.more (h : Widens j w ex) (sub : ∀ x, w.I x → w'.I x) (same : w'.g = w.g) :
    Widens j w' ex :=
  h.imp_right fun ⟨eq, F⟩ => ⟨eq, F.more sub same⟩

/-- They do not depend on the script. -/
theorem Widens.next {ctx : Context} {pl : Place} (h : Widens j w ex) (same : pl.vm = j.pl.vm) :
    Widens (j.next ctx pl) w ex := by
  refine h.imp_right fun ⟨eq, F⟩ => ⟨?_, ⟨?_, ?_⟩⟩
  · change ex = [(pl.vm + 288, 24)]
    rw [same, eq]
  · change ∀ I m, j.extra I m → j.extra (headless pl.vm I) m
    rw [same]
    exact F.extra
  · change Span (headless pl.vm w.I) (w.g + 16) 8
    rw [same]
    exact F.guard

/-- They survive the run of a script. -/
theorem Widens.went {k : Job} (h : Widens j w ex) (went : Went k w w' cost m heap) :
    Widens j w' ex :=
  h.imp_right fun ⟨eq, F⟩ => ⟨eq, F.went went⟩

end BtcLean.Impl.ISA.RV64.Loop
