import BtcLean.Impl.ISA.X86.BuildWitnessCheck
import BtcLean.Impl.ISA.X86.BuildWitnessCall

/-!
  # Returning to x86-64 buildWitnessProgram after a negative test

  Both an empty and a nonempty witness take the same nested call
  on a locking script outside the witness template.

  Checked claims:
  * IsWitnessProgram returns false and preserves the stored witness
    byte, the engine pointer and both saved caller words.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs : Word} {s t : State} {protect : Word → Prop}
  {respond : State → Option State}

/-- IsWitnessProgram returns false on the locking bytes, preserving
the receiver, witness byte and return slots in the calling frame. -/
theorem ToCheckWith.miss {start : State} {b : BitVec 8}
    (call : ToCheckWith b start.mem (frame sp) start.fsBase start.regs s)
    (check : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram start.mem)
    (test : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), start.mem (data + word i) = bytes[i].toBitVec)
    (engine : start.regs 0 = vm) (ptr : start.regs 6 = data)
    (len : start.regs 8 = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (absent : Script.witnessProgram? bytes = none) :
    Returns p s (fun t =>
      t.pc = btcdAMD64BuildWitnessProgramBase + 84 ∧ t.regs 4 = frame sp + 8 ∧
      t.regs 14 = start.regs 14 ∧ t.fsBase = start.fsBase ∧
      t.regs 46 = start.regs 46 ∧ t.regs 47 = start.regs 47 ∧ t.regs 0 = 0 ∧
      Framed start.mem t.mem (frame sp) 161 ∧ readLE t.mem (frame sp + 88) 8 = start.regs 5 ∧
      readLE t.mem (frame sp + 96) 8 = readLE start.mem (frame sp + 96) 8 ∧
      readLE t.mem (frame sp + 104) 8 = vm ∧
      readLE t.mem (frame sp + 160) 1 = b.zeroExtend 64) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := s
  obtain ⟨addr, top, _, thread, seg, lo, hi, arg, size, _, keep, dest, base, saved,
    recv, witness⟩ := call
  dsimp only at addr top thread seg lo hi arg size keep dest base saved recv witness
  subst pc tls
  have clear := textAway write test
  obtain ⟨before, t, trace, ret, last, pc, rsp, _, g, fs, l, h, no, mem⟩ :=
    returns_none (f := flags) (fs := start.fsBase) (keep.mapped clear check) test
      (clear.storeField 8 8 (by decide)) (write.field 8 8 (by decide)) top
      (by simpa using read.field 0 8 (by decide)) (by rw [dest]; decide)
      (arg.trans ptr) (size.trans len) bound script (outside.storeField 8 8 (by decide))
      (fun i hi => (keep.byte outside hi).trans (contents i hi)) absent
  refine ⟨before, t, trace, ret, last, pc.trans dest, rsp, g.trans thread, fs,
    l.trans lo, h.trans hi, no, ?_⟩
  rw [mem]
  refine ⟨Framed.write (by decide) keep, ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, base, saved, recv, engine, witness,
    and_self]

end BtcLean.Impl.ISA.X86.BuildWitness
