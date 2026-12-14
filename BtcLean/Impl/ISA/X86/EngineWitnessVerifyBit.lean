import BtcLean.Impl.ISA.X86.EngineWitnessVerifyRemove
import BtcLean.Impl.ISA.X86.ExecutePopPositive

/-!
  # The actual Boolean returned to x86-64 abstractVerify

  Checked claims:
  * The checked PopBool return consumes the newly produced slice.
    It reads the byte on match and uses the nil arm on mismatch.
  * The caller gets the original comparison bit in AL and a nil error.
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


variable {bit : Bool} {s : State}

/-- The pop and its caller change only their stack frame and
the engine's stack depth. -/
theorem verifiedMemory_read {a : Word} {n : Nat} (heap : Memory)
    (frame : DisjointRead equalFrame 512 a n) (depth : DisjointRead (window 0 + 296) 8 a n) :
    readLE (verifiedMemory heap) a n = readLE heap a n := by
  have save : DisjointRead (verifyFrame + 280) 8 a n := frame.storeField 288 8 (by decide)
  rw [verifiedMemory, nippedAt, depth.read_store, save.read_store,
    verifyNipMemory_framed _ _ _ frame]

/-- Both return instructions after the real pop are included in the
checked path, with the final Boolean in the low byte of RAX. -/
def CheckedBit (bit : Bool) (v out : State) : Prop :=
  (∃ s, RemovedBit bit v s ∧ Returns permissions s (· = out)) ∧
  out.pc = btcdAMD64AbstractVerifyBase + 42 ∧ out.regs 4 = equalFrame + 336 ∧
  out.regs 5 = equalFrame + 400 ∧ out.regs 14 = 0x6000 ∧ out.fsBase = v.fsBase ∧
  out.regs 46 = 0 ∧ out.regs 47 = 0 ∧ out.mem = verifiedMemory v.mem ∧
  out.regs 0 = boolLen bit ∧ out.regs 3 = 0 ∧ out.regs 1 = 0

/-- The two supported slices return their respective truth values
using the original PopBool empty and positive paths. -/
theorem RemovedBit.scan (run : RemovedBit bit v s)
    (pop : Loaded live old v.mem btcdAMD64PopBoolBase btcdAMD64PopBool
      (UserSpan permissions.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size))
    (value : bit = true → v.mem (window 6) = 1) : ∃ out, CheckedBit bit v out := by
  obtain ⟨⟨_, _, _, before, _, last, target, path, _, step, same⟩, pc, top, _, g, fs, lo, hi, mem,
    ptr, len, _, nil, _⟩ := id run
  subst target
  have map := Eval.preserve (before.1.trans (path.tail step)) pop.1 pop.2.1
  have saved : readLE s.mem (verifyFrame + 312) 8 = equalFrame + 400 ∧
      readLE s.mem (verifyFrame + 320) 8 = btcdAMD64AbstractVerifyBase + 42 := by
    change readLE s.mem (equalFrame + 320) 8 = equalFrame + 400 ∧
      readLE s.mem (equalFrame + 328) 8 = btcdAMD64AbstractVerifyBase + 42
    rw [mem]
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [verifiedMemory, nippedAt, verifyNipMemory, verifyMemory, verifyStores,
        DisjointRead.read_store, readLE_store64, and_self]
  have scan : Returns permissions s (fun t =>
      t.pc = btcdAMD64AbstractVerifyBase + 42 ∧ t.regs 4 = verifyFrame + 328 ∧
      t.regs 5 = equalFrame + 400 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧ t.mem = s.mem ∧
      t.regs 0 = boolLen bit ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
    have read : UserSpan permissions.readable verifyFrame 440 := readable (by decide)
    cases bit
    · have ret := leavePopEmptyAt (f := s.flags) (fs := s.fsBase) map pop.2.1 read
        top saved.1 saved.2 (by decide) nil len
      rw [← pc] at ret
      exact ret
    have one : readLE s.mem (window 6) 1 = 1 := by
      rw [mem, verifiedMemory_read _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)), Btcd.RiscV.readByte, value rfl]
      rfl
    have ret := leavePopPositiveAt (f := s.flags) (fs := s.fsBase) (n := 1)
      (buf := window 6) map pop.2.1 read top saved.1 saved.2 (by decide) nil len ptr
      (readable (by decide)) one (by decide) (by decide)
    rw [← pc] at ret
    exact ret
  obtain ⟨endState, t, via, decoded, lastStep, addr, rsp, bp, thread, tls, a, b, heap, rest⟩ := scan
  exact ⟨t, ⟨s, run, endState, t, via, decoded, lastStep, rfl⟩, addr, rsp, bp,
    thread.trans g, tls.trans fs, a.trans lo, b.trans hi, heap.trans mem, rest⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
