import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SpendImages

/-!
  # The Go byte-slice allocation called from RV64 code

  runtime.makeslice returns a fresh buffer. Its own instructions stay outside
  the proof. The contract is stated against the runtime's view of the heap,
  so that one library serves several allocations in a row.

  Checked claims:
  * A library that serves the allocation leads from the call to the return
    with a buffer that contains no byte in use.
  * A read of bytes that the call leaves alone keeps its value.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of an allocation of bytes. -/
structure SliceCall (p : Permissions) (cap : Nat) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The element type is the linked descriptor of the byte type. -/
  type : s.regs 10 = btcdRV64ByteTypeBase ∧ Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size
  /-- The slice starts empty. -/
  empty : s.regs 11 = 0
  /-- The requested capacity. -/
  size : s.regs 12 = word cap ∧ cap < 2 ^ 63

/-- The return of the allocation. Only the stack pointer and the goroutine
register are known to survive. -/
structure SliceReply (p : Permissions) (H : GoHeap) (cap : Nat) (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) cap
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) cap
  /-- The buffer was free. -/
  fresh : ∀ i, i < cap → ¬H.live s.mem (t.regs 10 + BitVec.ofNat 64 i)
  /-- The buffer is now in use. -/
  live : ∀ i, i < cap → H.live t.mem (t.regs 10 + BitVec.ofNat 64 i)
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge cap) s.mem t.mem
  /-- Bytes in use outside the records and the unused stack are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → t.mem x = s.mem x

/-- The library serves every allocation of bytes for which there is room. -/
structure Allocates (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s cap, SliceCall p cap s → H.charge cap ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s cap, SliceCall p cap s → H.charge cap ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a fresh buffer. -/
  effect : ∀ s t cap, SliceCall p cap s → lib.reply s t → SliceReply p H cap s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}
  {keep : Word → Prop} {a : Word} {cap n : Nat} {m heap : Memory}

/-- A run continues from every return of the allocation. -/
theorem Allocates.run (h : Allocates p lib H) (call : SliceCall p cap s)
    (room : H.charge cap ≤ H.room s.mem)
    (next : ∀ t, SliceReply p H cap s t → Served p lib post t) : Served p lib post s :=
  .call (h.ready s cap call room) (h.some s cap call room) fun t reply =>
    next t (h.effect s t cap call reply)

/-- A read of protected bytes keeps its value. -/
theorem read_kept (kept : ∀ x, keep x → heap x = m x) (span : Span keep a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (kept _ (span.2 n (Nat.lt_succ_self n)))

end BtcLean.Impl.ISA.RV64
