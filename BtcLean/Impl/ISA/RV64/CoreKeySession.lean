import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreSecpMapped

/-!
  # The fixed facts of the RV64 key verifier

  CPubKey::Verify requests no storage. Its changes stay inside the shared
  stack, so the code, the context and the stack guard keep their bytes.

  Checked claims:
  * Every change inside the stack preserves these facts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages

/-- What the verifier and its callees rely on at memory `m`. The range `S`
is the shared stack. -/
structure KeySession (p : Permissions) (S : Word × Nat) (cell guard : Word) (m : Memory) :
    Prop where
  /-- Core's code is mapped. -/
  linked : Linked p m
  /-- The secp256k1 code and context are mapped. -/
  secp : SecpMapped p m
  /-- The stack can be read. -/
  read : Span p.readable S.1 S.2
  /-- The stack can be written. -/
  write : Span p.writable S.1 S.2
  /-- The stack guard and its table entry lie outside the stack. -/
  seen : GuardSeen p m S.1 S.2 cell guard
  /-- So does the table entry for the pointer to the context. -/
  entryAway : Apart S (contextEntry, 8)
  /-- So does the pointer to the context. -/
  slotAway : Apart S (coreRV64SecpContextSlotBase, 8)
  /-- So does the context. -/
  contextAway : Apart S (coreRV64SecpContextBase, coreRV64SecpContextLoaded.size)

variable {p : Permissions} {S : Word × Nat} {cell guard sp : Word} {m heap : Memory}
  {rs : List (Word × Nat)} {depth size : Nat}

/-- Changes inside the stack preserve the facts. -/
theorem KeySession.changes (h : KeySession p S cell guard m) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r S) : KeySession p S cell guard heap := by
  have seen := h.seen.step keep inside .refl
  have keep : Changes [S] m heap := keep.parts fun r mem => ⟨S, by simp, inside r mem⟩
  have clear {r : Word × Nat} (away : Apart S r) : Clear [S] r.1 r.2 := .single away.reads
  exact ⟨h.linked.changes keep (by simpa using h.write), ⟨fun k =>
    ⟨keep.mapped (.single (writeApart h.write (h.secp.code k).2.2)) (h.secp.code k).1,
      (h.secp.code k).2⟩, (keep.read (clear h.entryAway)).trans h.secp.entry, h.secp.entryRead,
    (keep.read (clear h.slotAway)).trans h.secp.slot, h.secp.slotRead,
    keep.mapped (.single h.contextAway.reads) h.secp.context, h.secp.contextRead⟩, h.read,
    h.write, seen, h.entryAway, h.slotAway, h.contextAway⟩

set_option maxRecDepth 65536 in
/-- Every part of the stack can be used. -/
theorem KeySession.stack (h : KeySession p S cell guard m) {r : Word × Nat} (part : Part r S) :
    Span p.readable r.1 r.2 ∧ Span p.writable r.1 r.2 :=
  have use := span_part (data_span h.read h.write) part
    ⟨_, fun yes => p.protectedCode _ ((h.linked .shaReset).2.2.2 0 (by decide)) yes.2⟩
  ⟨⟨use.1, fun i lt => (use.2 i lt).1⟩, ⟨use.1, fun i lt => (use.2 i lt).2⟩⟩

/-- A frame on the stack is accessible. -/
theorem KeySession.room (h : KeySession p S cell guard m) (frame : StackFrame S depth size sp) :
    Room p depth size 0 sp :=
  ⟨frame.aligned, (h.stack frame.inside).1, (h.stack frame.inside).2⟩

/-- A routine sees the guard from its own frame. -/
theorem KeySession.frame (h : KeySession p S cell guard m) (frame : StackFrame S depth size sp) :
    GuardSeen p m (sp - BitVec.ofNat 64 depth) (depth + size) cell guard :=
  h.seen.step (rs := []) .refl (by simp) frame.inside

end BtcLean.Impl.ISA.RV64.CoreSpend
