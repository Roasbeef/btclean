import BtcLean.Impl.ISA.RV64.GoByteSliceReply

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
