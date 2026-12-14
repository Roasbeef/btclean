import BtcLean.Impl.ISA.X86.EngineWitnessEqualPlaced
import BtcLean.Impl.ISA.X86.ExecuteVerifyCall

/-!
  # Reaching the linked x86-64 verification helper

  Checked claims:
  * The helper takes the actual EQUALVERIFY record, receiver
    and error code after the opcodeEqual return.
  * It saves the opcode and status, then enters PopBool on
    the same main stack.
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


/-- The outer link and four words installed by abstractVerify
constitute the complete frame update before PopBool. -/
def verifyMemory (m : Memory) : Memory :=
  verifyStores (storeLE 8 m (equalFrame + 408) (btcdAMD64OpcodeEqualVerifyBase + 62))
    equalFrame (record btcdAMD64OpcodesBase 136)

/-- The guard and the main stack lie outside all five stores. -/
theorem verifyMemory_framed (m : Memory) :
    Framed m (verifyMemory m) equalFrame 512 := by
  unfold verifyMemory verifyStores
  iterate 5
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The helper has checked the Go stack guard and called PopBool
with the same engine's main stack. -/
def Checking (v out : State) : Prop :=
  (∃ entry, CheckedTrace permissions v entry ∧ entry.pc = btcdAMD64AbstractVerifyBase ∧
    entry.regs 0 = record btcdAMD64OpcodesBase 136 ∧ entry.regs 3 = window 0 ∧
    entry.regs 1 = 21 ∧ CheckedTrace permissions entry out) ∧
  out.pc = btcdAMD64PopBoolBase ∧ out.regs 4 = equalFrame + 328 ∧
  out.regs 5 = equalFrame + 400 ∧ out.regs 14 = 0x6000 ∧ out.fsBase = v.fsBase ∧
  out.regs 46 = 0 ∧ out.regs 47 = 0 ∧ out.regs 0 = window 0 + 288 ∧
  out.mem = verifyMemory v.mem

/-- The nil error returned by opcodeEqual takes the real +62 call
to abstractVerify and the linked +42 call to PopBool. -/
theorem EqualBack.check {s : State} (back : EqualBack s v) (links : VerifyLinks v.mem)
    (code : EqualCode v.mem) (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out, Checking v out := by
  obtain ⟨_, pc, top, bp, g, _, lo, hi, _, nil, _⟩ := back
  have write : UserSpan permissions.writable equalFrame 512 := writable (by decide) (by decide)
  have entry := callVerify (f := v.flags) (fs := v.fsBase)
    code.handler.1 code.handler.2.1 (readable (by decide)) write top nil links.1 links.2.1
  rw [← pc] at entry
  obtain ⟨_, t, path, addr, stack, base, gg, fs, l, h, op, vm, tag, mem⟩ := entry
  have thread := gg.trans g
  have saved : readLE t.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), guard]
  have check := verifyPop (f := t.flags) (fs := t.fsBase)
    (Eval.preserve path code.verify.1 code.verify.2.1) code.verify.2.1
    (missesText write code.verify.2.1) write (readable (by decide))
    (by rw [thread]; exact readable (by decide)) (by rw [thread, saved]; decide)
    stack (base.trans bp) op vm tag
  rw [← addr] at check
  obtain ⟨_, u, via, target, rsp, rbp, gr, tls, low, high, arg, same⟩ := check
  rw [mem] at same
  exact ⟨u, ⟨t, path, addr, op, vm, tag, via⟩, target, rsp, rbp, gr.trans thread,
    tls.trans fs, low.trans (l.trans lo), high.trans (h.trans hi), arg, same⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
