import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The objects of a Go routine during a CALL on x86-64

  A CALL stores its return address below the frame of the caller. The callee
  then sees the digest and the slices of the caller at the lower stack pointer.

  Checked claims:
  * The digest, the slices and the room of the heap are the same for the
    callee.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Enters

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {m start : Memory}
  {sp g base ret o x src len : Word} {depth top d slots n : Nat} {msg : List UInt8} {u : State}

/-- The CALL changes nothing that the caller can see. -/
theorem hidden (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 ≤ depth) : GoEffect p writerAssert H sp [] 0 m u.mem := by
  rw [h.2]
  exact pushed f deep

/-- The frame of the caller after the CALL. -/
theorem frame (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 ≤ depth) : GoFrame p H ⟨sp, depth, top⟩ g J start u.mem := by
  rw [h.2]
  exact f.push deep

/-- The frame of the callee. -/
theorem callee (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top) :
    GoFrame p H ⟨u.regs 4, d, slots⟩ (u.regs 14) J start u.mem := by
  rw [h.1.stack, h.1.thread]
  exact (h.frame f (by omega)).callee (k := 8) deep fits rfl

/-- The words above the return address belong to the frame of the caller. -/
theorem up (h : Enters base ret sp g m u) : u.regs 4 + 8 = sp := by
  rw [h.1.stack, BitVec.sub_add_cancel]

/-- The return address on the stack. -/
theorem link (h : Enters base ret sp g m u) : readLE u.mem (u.regs 4) 8 = ret := by
  rw [h.2, h.1.stack]
  exact Scan.read_eight _ _ _

/-- An object of the caller, as the callee sees it. -/
theorem owned (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top) (k : GoOwned p H ⟨sp, depth, top⟩ I o n m) :
    GoOwned p H ⟨u.regs 4, d, slots⟩ I o n u.mem := by
  rw [h.1.stack]
  exact (k.after (h.hidden f (by omega)).grown).callee (h.frame f (by omega)) (k := 8) deep fits

/-- The digest of the caller, as the callee sees it. -/
theorem sink (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top) (k : GoSink p H ⟨sp, depth, top⟩ I o msg m) :
    GoSink p H ⟨u.regs 4, d, slots⟩ I o msg u.mem :=
  ⟨h.owned f deep fits k.toGoOwned, k.aligned,
    (k.after (h.hidden f (by omega)) fun _ mem => by cases mem).stream⟩

/-- A slice of the caller, as the callee sees it. -/
theorem source (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top) (k : Source p H ⟨sp, depth, top⟩ m src n) :
    Source p H ⟨u.regs 4, d, slots⟩ u.mem src n := by
  rw [h.1.stack]
  have safe := k.2.1.mono fun _ s => GoHeap.Safe.grown s (h.hidden f (by omega)).grown
  exact Source.callee (k := 8) ⟨k.1, safe, k.2.2⟩ f.held deep fits

/-- The bytes of a slice. -/
theorem argument (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 ≤ depth) (safe : Span (H.Safe sp m) src len.toNat) :
    ShaReply.argument u.mem src len = ShaReply.argument m src len :=
  (h.hidden f deep).argument safe fun _ mem => by cases mem

/-- The room of the heap. -/
theorem room (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g J start m)
    (deep : 8 ≤ depth) : H.room m ≤ H.room u.mem := (h.hidden f deep).grown.room

end Enters

end BtcLean.Impl.ISA.X86
