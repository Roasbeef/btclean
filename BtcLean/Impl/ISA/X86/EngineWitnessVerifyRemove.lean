import BtcLean.Impl.ISA.X86.EngineWitnessVerifyNip

/-!
  # Removing the x86-64 comparison result

  Checked claims:
  * The ordinary nipN return is checked on the third slot.
  * The depth drops to two with the actual pointer, length and
    capacity available to the Boolean scan.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {u : State} {bit : Bool}

/-- The pop stores the previous base pointer and the new depth. -/
def verifiedMemory (m : Memory) : Memory :=
  nippedAt (verifyNipMemory m) verifyFrame (window 0) 2

/-- The two-slot stack supplied to the verification helper comes
from a checked nipN return, including the actual slice capacity. -/
def RemovedBit (bit : Bool) (v out : State) : Prop :=
  (∃ t s, Checking v t ∧ VerifyNip v s ∧ CheckedTrace permissions t s ∧
    Returns permissions s (· = out)) ∧
  out.pc = btcdAMD64PopBoolBase + 22 ∧ out.regs 4 = verifyFrame + 296 ∧
  out.regs 5 = verifyFrame + 312 ∧ out.regs 14 = 0x6000 ∧ out.fsBase = v.fsBase ∧
  out.regs 46 = 0 ∧ out.regs 47 = 0 ∧ out.mem = verifiedMemory v.mem ∧
  out.regs 0 = boolPtr bit ∧ out.regs 3 = boolLen bit ∧
  out.regs 1 = boolLen bit ∧ out.regs 7 = 0 ∧ out.regs 6 = 0

/-- The linked pop returns the Boolean slice installed by the inner
comparison and leaves the other two entries occupied. -/
theorem Checking.remove {s : State} (check : Checking v u) (next : VerifyNip v s)
    (trace : CheckedTrace permissions u s)
    (image : Loaded live old v.mem btcdAMD64NipNBase btcdAMD64NipN
      (UserSpan permissions.executable btcdAMD64NipNBase btcdAMD64NipN.size))
    (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000)
    (stack : EqualStack m v.mem sig signature key bit) :
    ∃ out, RemovedBit bit v out := by
  obtain ⟨path, pc, top, bp, g, fs, lo, hi, arg, idx, mem⟩ := id next
  have kept : Framed v.mem s.mem equalFrame 512 := mem.symm ▸ verifyNipMemory_framed v.mem
  have slice {x a b d : Word} (apart : DisjointRead equalFrame 512 x 24)
      (slot : SliceAt v.mem x a b d) : SliceAt s.mem x a b d :=
    ⟨(kept _ _ (apart.field 0 8 (by decide))).trans slot.1,
      (kept _ _ (apart.field 8 8 (by decide))).trans slot.2.1,
      (kept _ _ (apart.field 16 8 (by decide))).trans slot.2.2⟩
  have write : UserSpan permissions.writable verifyFrame 440 := writable (by decide) (by decide)
  have engine : Allocated permissions live old (window 0) 440 :=
    EngineWitness.allocate initial (by decide) (by decide)
  have main := engine.2.1
  have saved : readLE s.mem (0x6000 + 16) 8 = 0x7000 :=
    (kept _ _ (separate (by decide) (by decide) (by decide))).trans guard
  have run := nipAt (d := 2) (f := s.flags) (fs := s.fsBase) (main := window 2)
    (Eval.preserve path image.1 image.2.1) image.2.1 (missesText write image.2.1)
    (missesText main image.2.1) write (readable (by decide)) (readable (by decide)) main
    (readable (by decide)) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) top bp
    (by rw [g]; exact readable (by decide)) (by rw [g, saved]; decide) arg idx
    (slice (separate (by decide) (by decide) (by decide)) stack.main) (by decide)
    (slice (separate (by decide) (by decide) (by decide)) stack.top)
    (by rw [mem]; exact readLE_store64 ..)
  rw [← pc] at run
  obtain ⟨last, out, steps, ret, step, addr, rsp, rbp, thread, tls, l, h, heap, rest⟩ := run
  rw [mem] at heap
  exact ⟨out, ⟨u, s, check, next, trace, last, out, steps, ret, step, rfl⟩, addr, rsp, rbp,
    thread.trans g, tls.trans fs, l.trans lo, h.trans hi, heap, rest⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
