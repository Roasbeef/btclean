import BtcLean.Impl.ISA.RV64.EvalInitialSlots

/-!
  # Interpreter positions with a leading null item

  Checked claims:
  * After the key read the caller owns one null slot and the key reader.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {base sp guard canary stop cursor buf array : Word} {r regs : Nat → Word} {m : Memory}
  {s t : State} {cap count : Nat} {token : Script.Token} {items : Items}

/-- The position counts pushes in this invocation alone. The stack
also contains every item inherited from the preceding script. -/
structure Loop (p : Permissions) (live : Word → Prop) (base sp guard canary stop : Word)
    (r : Nat → Word) (m : Memory) (items : Items) (array : Word) (count : Nat)
    (buf : Word) (cap : Nat) (cursor : Word) (s : State) (index : Nat) : Prop where
  /-- The caller and position registers have their exact values. -/
  regs : Registers r sp stop index s.regs
  /-- The frame and external live data are intact. -/
  frame : Stable p live base sp guard canary r m s.mem
  /-- The caller stack and reader occupy separate storage. -/
  stack : Slots p live s.mem (r 10) items array count buf cap
  /-- The reader retains its allocation even if the new data are shorter. -/
  vector : ∃ last, Output.Header s.mem (sp + 312) buf last (buf + word cap)
  /-- The next cursor is recorded in the actual interpreter slot. -/
  cur : readLE s.mem (sp + 208) 8 = cursor
  /-- The live executable images are still mapped. -/
  images : Images p live m s.mem

/-- A single null item contributes no protected payload bytes. -/
theorem withZero (live : Word → Prop) : withItems live [(0, [])] = live := by
  funext x
  simp [withItems]

/-- The first slot and the key reader satisfy the insertion invariant. -/
theorem KeyRead.loop (h : KeyRead p live base sp guard canary stop r m array cursor buf token t) :
    Loop p live base sp guard canary stop r m [(0, [])] array 1 buf token.data.length
      (cursor + word token.byteSize) t 1 := by
  refine ⟨h.regs, h.frame, ⟨by decide, by decide, h.header,
    ⟨?_, .zero, ?_⟩, ?_⟩, ⟨_, h.key.1⟩, h.cur, h.images⟩
  · intro i ok
    obtain rfl : i = 0 := by simpa using ok
    simpa [word] using (show Output.Holds t.mem array 0 0 [] from
      ⟨h.empty, by simp⟩)
  · rw [withZero]
    exact h.alloc
  · rw [protect, withZero]
    exact h.fresh

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
