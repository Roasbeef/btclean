import BtcLean.Impl.ISA.X86.EngineWitnessVerifyEnter

/-!
  # The x86-64 PopBool call in abstractVerify

  Checked claims:
  * The reached PopBool stores its frame and calls nipN at index zero.
  * All seven writes remain inside the same private frame.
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


/-- The PopBool caller is eight bytes higher than the corresponding
caller in opcodeEqual, so the existing nipN frame starts here. -/
def verifyFrame : Word := equalFrame + 8

/-- Push the saved frame pointer and the PopBool return link. -/
def verifyNipMemory (m : Memory) : Memory :=
  storeLE 8 (storeLE 8 (verifyMemory m) (equalFrame + 320) (equalFrame + 400))
    (equalFrame + 296) (btcdAMD64PopBoolBase + 22)

/-- The guard, main stack and all its backing storage survive
the checked frame setup. -/
theorem verifyNipMemory_framed (m : Memory) :
    Framed m (verifyNipMemory m) equalFrame 512 := by
  unfold verifyNipMemory
  iterate 2
    apply Framed.write
    · decide
  exact verifyMemory_framed m

/-- The new PopBool call passes the main stack and index zero to
nipN with the correct link and saved base pointer. -/
def VerifyNip (s t : State) : Prop :=
  CheckedTrace permissions s t ∧ t.pc = btcdAMD64NipNBase ∧ t.regs 4 = verifyFrame + 288 ∧
  t.regs 5 = verifyFrame + 312 ∧ t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase ∧
  t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = window 0 + 288 ∧ t.regs 3 = 0 ∧
  t.mem = verifyNipMemory s.mem

/-- The checked call chain enters nipN with the actual endpoint of
the wrapper as its origin. -/
theorem Checking.nip {t : State} (check : Checking v t)
    (pop : Loaded live old v.mem btcdAMD64PopBoolBase btcdAMD64PopBool
      (UserSpan permissions.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size))
    (guard : readLE v.mem (0x6000 + 16) 8 = 0x7000) :
    ∃ out, VerifyNip v out ∧ CheckedTrace permissions t out := by
  obtain ⟨⟨_, before, _, _, _, _, after⟩, pc, top, bp, g, fs, lo, hi, arg, mem⟩ := check
  have path := before.trans after
  have write : UserSpan permissions.writable verifyFrame 440 := writable (by decide) (by decide)
  have saved : readLE t.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [mem, verifyMemory_framed _ _ _ (separate (by decide) (by decide) (by decide)), guard]
  have req := callNipAt (f := t.flags) (fs := t.fsBase)
    (Eval.preserve path pop.1 pop.2.1) pop.2.1 (missesText write pop.2.1)
    write top bp (by rw [g]; exact readable (by decide)) (by rw [g, saved]; decide)
  rw [← pc] at req
  obtain ⟨_, u, trace, addr, rsp, rbp, gr, tls, l, h, recv, idx, same⟩ := req
  rw [mem, pc] at same
  exact ⟨u, ⟨path.trans trace, addr, rsp, rbp, gr.trans g, tls.trans fs,
    l.trans lo, h.trans hi, recv.trans arg, idx, same⟩, trace⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
