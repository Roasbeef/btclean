import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.StackFrame
import BtcLean.Impl.ISA.X86.SecpMapped

/-!
  # The fixed facts of the x86-64 key verifier

  CPubKey::Verify requests no storage. Its changes stay inside the shared
  stack, so the code, the context and the stack guard keep their bytes.

  Checked claims:
  * Every change inside the stack preserves these facts.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- What the verifier and its callees rely on at memory `m`. The range `S`
is the shared stack. -/
structure KeySession (p : Permissions) (S : Word × Nat) (fs : Word) (m : Memory) : Prop where
  /-- Core's code is mapped. -/
  linked : Linked p m
  /-- The secp256k1 code and context are mapped. -/
  secp : SecpMapped p m
  /-- The stack can be read. -/
  read : UserSpan p.readable S.1 S.2
  /-- The stack can be written. -/
  write : UserSpan p.writable S.1 S.2
  /-- The stack guard can be read. -/
  tls : UserSpan p.readable (fs + 40#64) 8
  /-- It is not on the stack. -/
  guardAway : Apart S (fs + 40#64, 8)
  /-- Nor is the pointer to the context. -/
  slotAway : Apart S (coreAMD64SecpContextSlotBase, 8)
  /-- Nor is the context. -/
  contextAway : Apart S (coreAMD64SecpContextBase, coreAMD64SecpContextLoaded.size)

variable {p : Permissions} {S : Word × Nat} {fs sp : Word} {m heap : Memory}
  {rs : List (Word × Nat)} {depth size : Nat}

/-- Changes inside the stack preserve the facts and the guard. -/
theorem KeySession.changes (h : KeySession p S fs m) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r S) :
    KeySession p S fs heap ∧ readLE heap (fs + 40#64) 8 = readLE m (fs + 40#64) 8 := by
  have keep : Changes [S] m heap := keep.parts fun r mem => ⟨S, by simp, inside r mem⟩
  have clear {r : Word × Nat} (away : Apart S r) : Clear [S] r.1 r.2 := .single away.reads
  refine ⟨⟨h.linked.changes keep (by simpa using h.write), ⟨fun k =>
    ⟨keep.mapped (.single (h.write.apart (h.secp.code k).2)) (h.secp.code k).1,
      (h.secp.code k).2⟩, (keep.read (clear h.slotAway)).trans h.secp.slot, h.secp.slotRead,
    keep.mapped (.single h.contextAway.reads) h.secp.context, h.secp.contextRead⟩, h.read,
    h.write, h.tls, h.guardAway, h.slotAway, h.contextAway⟩, keep.read (clear h.guardAway)⟩

/-- A frame on the stack is accessible. -/
theorem KeySession.room (h : KeySession p S fs m) (frame : StackFrame S depth size sp)
    (small : depth + size < 2 ^ 47) : StackRoom p depth size 0 sp :=
  ⟨frame.aligned, span_part h.read frame.inside small, span_part h.write frame.inside small⟩

end BtcLean.Impl.ISA.X86.CheckSig
