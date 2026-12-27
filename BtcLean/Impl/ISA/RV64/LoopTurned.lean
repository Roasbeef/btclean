import BtcLean.Impl.ISA.RV64.LoopForward

/-!
  # What the last part of Step changes on RV64

  All cases at the end of a script go through the last part of Step. It stores
  the index, the position of the last OP_CODESEPARATOR and the tokenizer.

  Checked claims:
  * These are the only changes outside of Step's frame.
  * The frame of the loop and all engine fields behind the tokenizer stay the
    same.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm back link : Word}
  {I : Word → Prop} {m : Memory} {i k : Nat} {S : Scripts} {t : State}

/-- The words that the last part of Step may change. -/
def lastWords (vm : Word) : List (Word × Nat) := [(vm + 152, 8), (vm + 168, 8), (vm + 176, 88)]

/-- The changes of the last part as changes of the loop. -/
theorem Turned.spent (T : Turned a g vm back S i k m t) (h : Frames p H a g I vm m)
    (own : ∀ q ∈ lastWords vm, GoOwned p H a I q.1 q.2 m) :
    GoSpent H a.sp (lastWords vm) 0 m t.mem :=
  .changed h.frame T.changes (by have := h.area.1; omega) (by decide)
    fun _ mine q one => owned_free (own q one) mine

/-- The last part keeps the frame of the loop. -/
theorem Turned.hold (T : Turned a g vm back S i k m t) (h : Frames p H a g I vm m)
    (keeps : Keeps back vm a.sp m) (hold : Holding link vm a.sp m) :
    Holding link vm a.sp t.mem :=
  (h.words T.changes (fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨152, rfl, show 152 + 8 ≤ 440 by decide⟩
    · exact ⟨168, rfl, show 168 + 8 ≤ 440 by decide⟩
    · exact ⟨176, rfl, show 176 + 88 ≤ 440 by decide⟩) keeps hold).2

/-- The last part keeps the fields behind the tokenizer. -/
theorem Turned.high (T : Turned a g vm back S i k m t) (h : Frames p H a g I vm m) (off : Nat)
    (fits : off + 8 ≤ 440) (high : 264 ≤ off) :
    readLE t.mem (vm + word off) 8 = readLE m (vm + word off) 8 :=
  T.changes.read fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · have := h.apart.flip.storeField 120 88 (by decide) |>.field off 8 fits
      rwa [show a.sp - word 256 + BitVec.ofNat 64 120 = a.sp - word 136 by
        rw [word, word]; bv_omega] at this
    · exact fields_apart vm (i := off) (n := 8) (j := 152) (k := 8) (by omega) (by omega)
    · exact fields_apart vm (i := off) (n := 8) (j := 168) (k := 8) (by omega) (by omega)
    · exact fields_apart vm (i := off) (n := 8) (j := 176) (k := 88) (by omega) (by omega)

/-- The last part of Step keeps the header of the list of scripts. -/
theorem Turned.low (T : Turned a g vm back S i k m t)
    (h : Frames p H a g I vm m) (off : Nat) (fits : off + 8 ≤ 152) :
    readLE t.mem (vm + word off) 8 = readLE m (vm + word off) 8 :=
  T.changes.read fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · have := h.apart.flip.storeField 120 88 (by decide) |>.field off 8 (by omega)
      rwa [show a.sp - word 256 + BitVec.ofNat 64 120 = a.sp - word 136 by
        rw [word, word]; bv_omega] at this
    · exact fields_apart vm (i := off) (n := 8) (j := 152) (k := 8) (by omega) (by omega)
    · exact fields_apart vm (i := off) (n := 8) (j := 168) (k := 8) (by omega) (by omega)
    · exact fields_apart vm (i := off) (n := 8) (j := 176) (k := 88) (by omega) (by omega)

/-- The changes of the last part are changes of the default case. -/
theorem last_advance {pl : Place} {sp : Word} {heap : Memory} {cost : Nat}
    (spent : GoSpent H sp (lastWords pl.vm) cost m heap) :
    GoSpent H sp (advanceWords pl) cost m heap :=
  spent.mono fun q one => by
    have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
    simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact ⟨(pl.vm + 152, 16), .head _, 0, zero _, show 0 + 8 ≤ 16 by decide⟩
    · exact ⟨(pl.vm + 168, 8), by simp [advanceWords], 0, zero _, le_rfl⟩
    · exact ⟨(pl.vm + 176, 112), .tail _ (.head _), 0, zero _, show 0 + 88 ≤ 112 by decide⟩

/-- The loop owns the words that the last part of Step may change. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Primed.last_own {j : Job} {w : Turn} (h : Primed j w m) :
    ∀ q ∈ lastWords j.pl.vm, GoOwned j.p j.H w.a w.I q.1 q.2 m := by
  intro q mem
  simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact h.index_own.1
  · exact h.advance_own (j.pl.vm + 168, 8) (by simp [advanceWords])
  · have := owned_part (h.advance_own (j.pl.vm + 176, 112) (by simp [advanceWords])) (off := 0)
      (k := 88) (show 0 + 88 ≤ 112 by decide)
    rwa [show j.pl.vm + 176 + word 0 = j.pl.vm + 176 from BitVec.add_zero _] at this

end BtcLean.Impl.ISA.RV64.Loop
