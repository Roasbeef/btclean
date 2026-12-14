import BtcLean.Impl.ISA.X86.EvalPayloadFirst

/-!
  # Live x86-64 memory between GetScriptOp and stack insertion

  The temporary buffer joins the live set for the two allocations
  in the copy helper. Pushing its link cannot change the data.

  Checked claims:
  * The reader preserves the helper image, allocator and thread key.
  * The next call preserves the stack object and source vector.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

open Numeric (pushLink pushLink_read)

/-- The copy helper must keep the reader's buffer as well as the old live set. -/
def withBuffer (live : Word → Prop) (buf : Word) (n : Nat) (x : Word) : Prop :=
  live x ∨ (x - buf).toNat < n

/-- Every byte of a fresh buffer belongs to the extended live set. -/
theorem bufferLive
    (fresh : Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 buf n) :
    Span (withBuffer live buf n) buf n := by
  refine ⟨fresh.2.1.1, ?_⟩
  intro i hi
  right
  have := fresh.2.2.2.1
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The extra protected bytes preserve the copy helper's input assumptions. -/
theorem withSource {more : Word → Prop} (env : StackCopy.Inputs p live m r base sp fs canary)
    (extend : ∀ x, live x → more x) : StackCopy.Inputs p more m r base sp fs canary :=
  { env with
    frame := env.frame.mono extend
    code := ⟨env.code.span.mono extend, env.code.apart, env.code.mapped⟩
    alloc := ⟨env.alloc.span.mono extend, env.alloc.apart, env.alloc.mapped⟩
    key := ⟨env.key.1.mono extend, env.key.2⟩
    output := ⟨env.output.1.mono extend, env.output.2⟩
    source := ⟨env.source.1.mono extend, env.source.2⟩ }

/-- The call and reader allocation preserve the insertion helper and
the canary outside both stack frames. -/
theorem Inputs.resources (env : Inputs p live m r base sp low fs err canary data n)
    (path : Allocated p live response base sp low buf k ⟨base, r, f, m, fs⟩ t)
    (before : Framed (pending err (r 9) m) heap sp 1848)
    (keep : Kept live low sp heap t.mem)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (apart : Eval.Outside err (r 9) (fs + 40) 8) :
    Eval.Copy.Resources p live t.mem (base + 1094) sp low (r 7) fs canary := by
  have h := env.copy
  have key := h.key
  unfold Allocated at path
  have eq := (keep.external key.1 key.2.2.2.1 safe).trans
    ((before _ _ safe).trans (pending_read m apart))
  exact { h with
    code := ⟨h.code.span, h.code.apart,
      path.mapped h.code.mapped h.exec (env.liveText h.code.span h.exec)⟩
    alloc := ⟨h.alloc.span, h.alloc.apart,
      path.mapped h.alloc.mapped h.entry (env.liveText h.alloc.span h.entry)⟩
    key := ⟨key.1, key.2.1, eq.trans key.2.2.1, key.2.2.2⟩ }

/-- The stack still has a null header after initialization and the read. -/
theorem stackEmpty (env : Inputs p live m r base sp low fs err canary data n)
    (before : Framed (pending err (r 9) m) heap sp 1848) (keep : Kept live low sp heap out)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24) :
    Output.Header out (r 7) 0 0 0 := by
  have parent := Output.narrow env.reserved.away.flip (show 1848 ≤ 1856 by decide)
  apply empty.after
  intro i hi
  have safe := parent.field i 8 hi
  have main := env.copy.output
  exact (keep.external (main.1.field i 8 hi) (main.2.2.2.field i 8 hi) safe).trans
    ((before _ _ safe).trans (pending_read m (apart.field i 8 hi)))

/-- The pushed return address misses every byte of the fresh buffer
and the caller's three source pointers. -/
theorem payloadAfterAt {cap : Nat} {bytes : List UInt8} {link : Word}
    (top : sp = low + 136) (frame : Span live (low + 16) 120)
    (fresh : Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 buf cap)
    (fits : bytes.length ≤ cap)
    (vec : Output.Holds m (sp + 288#64) buf (buf + word cap) bytes) :
    Output.Holds (pushLink m low link) (sp + 288#64) buf (buf + word cap) bytes := by
  have slot := frame.field 112 8 (by decide)
  rw [BitVec.add_assoc] at slot
  have untouched : Framed m (pushLink m low link) (low + 128#64) 8 :=
    fun _ _ apart => apart.read_store _ _
  exact ⟨vec.1.after (fun i hi =>
      pushLink_read (((above top).field 288 24 (by decide)).field i 8 hi) m),
    fun i hi => (untouched.byte (fresh.apart slot).flip (lt_of_lt_of_le hi fits)).trans
      (vec.2 i hi)⟩

/-- The first reader fills its entire fresh buffer. The pushed link
preserves its header and bytes. -/
theorem payloadAfter {bytes : List UInt8} {link : Word}
    (top : sp = low + 136) (frame : Span live (low + 16) 120)
    (fresh : Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 buf bytes.length)
    (vec : Output.Holds m (sp + 288#64) buf (buf + word bytes.length) bytes) :
    Output.Holds (pushLink m low link) (sp + 288#64) buf (buf + word bytes.length) bytes :=
  payloadAfterAt top frame fresh le_rfl vec

end BtcLean.Impl.ISA.X86.Eval.Payload
