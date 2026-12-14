import BtcLean.Impl.ISA.RV64.NextPublishAccess
import BtcLean.Impl.ISA.RV64.Failure

/-!
  # Checked RV64 return from a failed token read

  All three malformed pushes call concatstring4 and convT. The two
  runtime responses supply the concatenated message and its boxed error
  value. The linked caller selects the reason, installs the interface
  and returns false.

  Checked claims:
  * A failed Token.read at a live cursor gives an instruction-checked
    path to the first call, between both calls and through the final RET.
  * The receiver has an incremented ordinal and non-nil boxed error.
    Its cursor, opcode pointer and payload slice header are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- A malformed push reads its opcode name and uses a local copy of
the error before reloading the receiver and publishing the interface. -/
structure ErrorAccess (p : Permissions) (sp : Word) (op : UInt8) : Prop where
  /-- The linked record's name pointer is readable. -/
  name : DataAccess p.readable (record btcdRV64OpcodesBase op + 8) 8
  /-- The name length is readable. -/
  len : DataAccess p.readable (record btcdRV64OpcodesBase op + 16) 8
  /-- The local frame holds the three-word error value. -/
  write : Span p.writable (frame sp) 104
  /-- The caller's saved receiver can be reloaded after the two calls. -/
  spill : DataAccess p.readable (frame sp + 112) 8
  /-- The linked trampoline to concatstring4 is executable. -/
  toString : TextAccess p btcdRV64ConcatString4TrampolineBase
    btcdRV64ConcatString4Trampoline.size
  /-- The linked trampoline to convT is executable. -/
  toBox : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap : Nat} {lt : pos < bytes.length} {protect : Word → Prop} {respond : State → Option State}

private theorem beforeConcat :
    (writes (r 2) (r 10)).Preserves protect m (spilled r m) := by
  intro a n _ safe
  have slot : Apart (frame (r 2)) a n := fun i hi =>
    le_trans (by decide : 8 ≤ 104) (safe.1 i hi)
  exact (safe.2.1.read_store _ _).trans
    (read_advanced slot (safe.2.2.storeField 32 4 (by decide)) _ _ _)

/-- A malformed push at any represented cursor returns false after the
two specified runtime responses. The checked return publishes the boxed
error and preserves the caller's protected reads outside the local frame,
receiver spill and tokenizer. -/
theorem checked_failed_read (h : PushAccess p r m data bytes pos cap lt)
    (access : ErrorAccess p (r 2) bytes[pos])
    (layout : ErrorLayout protect p.readable m (r 2) (r 10))
    (runtime : ErrorRuntime respond protect p.readable ⟨btcdRV64NextBase, r, m⟩
      (frame (r 2)) (r 27))
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    ∃ why s cur heap, FailedAt m data bytes[pos] pos bytes.length why ∧
      CheckedTrace p ⟨btcdRV64NextBase, r, m⟩ s ∧
      ConcatArgs s.mem (frame (r 2)) (r 27) bytes[pos] why s.regs ∧
      ViaError p respond why s ⟨afterBox why, cur, heap⟩ ∧
      Returns p ⟨afterBox why, cur, heap⟩ (fun t =>
        t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        (writes (r 2) (r 10)).Preserves protect m t.mem ∧
        Rejected protect p.readable m t.mem (r 10) btcdRV64ErrorITabBase
          (message s.mem (strings s.regs))) := by
  obtain ⟨why, reason, s, path, pc, snapshot, args⟩ :=
    checked_concat h bad access.name access.len layout.toString.1 access.toString
  have first : (writes (r 2) (r 10)).Preserves protect m s.mem := by
    rw [snapshot]
    exact beforeConcat
  have names := first.names layout.names layout.table
    ⟨layout.records, h.spill.2.1.2.2.1, h.safe.2.2.1⟩
  obtain ⟨⟨q, cur, heap⟩, calls, dest, sp, thread, kept, value⟩ :=
    checked_box_of_concat h.entry.text access.toBox access.write h.entry.link.1 runtime
      path pc args names layout.data (layout.concat.after first) (layout.code.after first)
      (layout.toBox.after first) (layout.box.after first) layout.code.2.1 layout.toBox.2.1
      layout.box.2.1 layout.localArea layout.access layout.code.2.2.1 layout.toBox.2.2.1
      layout.box.2.2.1
  dsimp only at dest sp thread kept value
  subst q
  have same : SameReceiver (r 10) (advanced r m) s.mem := by
    rw [snapshot]
    exact SameReceiver.write (fun _ _ _ => rfl) h.spill.1
  have old := same.across kept layout.receiver (layout.separate.storeField 80 24 (by decide))
  have all : (writes (r 2) (r 10)).Preserves protect m heap := by
    intro a n stable away
    have disjoint := away.1.storeField 80 24 (by decide : 80 + 24 ≤ 104)
    exact (kept a n stable disjoint).trans (first a n stable away)
  have ret : readLE heap (frame (r 2)) 8 = r 1 := by
    have apart : DisjointRead (frame (r 2) + 80) 24 (frame (r 2) + 0#64) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at apart
    rw [kept _ _ layout.link apart, snapshot]
    exact h.saved
  have ptr : readLE heap (frame (r 2) + 112) 8 = r 10 := by
    rw [kept _ _ layout.saved (DisjointRead.atOffsets _ (by decide)), snapshot, spilled,
      readLE_store64]
  have off := (all _ _ layout.barrier layout.flag).trans h.input.disabled
  obtain ⟨before, t, tail, dec, last, ra, out, rsp, g, no, memory, installed⟩ :=
    checked_publish_error cur heap why (r 10) (r 1) (r 2) (layout.code.after all)
      h.entry.text h.entry.link access.spill h.write h.entry.aligned h.barrier h.text
      h.link.1.flip sp ret h.aligned ptr h.flag off
  refine ⟨why, s, cur, heap, reason, path, args, calls, before, t, tail, dec, last, ra, out,
    rsp, g.trans thread, no, ?_, ?_⟩
  · intro a n stable away
    rw [memory]
    exact (setError_framed _ _ _ _ _ _ away.2.2).trans (all a n stable away)
  · have bump : Attempted (r 10) m (advanced r m) :=
      attempted _ _ _ _ _ h.link.1 (advanced_ordinal r m)
    exact bump.reject old layout.receiver value memory installed

end BtcLean.Impl.ISA.RV64.Next
