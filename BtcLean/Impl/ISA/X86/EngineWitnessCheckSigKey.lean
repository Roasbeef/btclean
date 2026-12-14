import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigTake

/-!
  # The checked x86-64 pop of the selected public key

  Checked claims:
  * The first nipN call uses the occupied second slot.
  * Its return supplies all three words of the original key slice.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The saved frame and public key request touch only the
handler's local storage and input spills. -/
theorem checkSaved_frame (s : State) :
    Framed s.mem (checkSaved s.mem checkFrame (window 0) (s.regs 5)) checkFrame 1400 := by
  unfold checkSaved
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The first nipN receives the main stack at depth two. The three
returned words identify the key after the first complete push. -/
def KeyTaken (sig : List UInt8) (signature key : Script.Token) (s t : State) : Prop :=
  ∃ u, CheckedTrace permissions s u ∧ u.pc = btcdAMD64NipNBase ∧
    u.mem = checkSaved s.mem checkFrame (window 0) (s.regs 5) ∧
    u.fsBase = s.fsBase ∧ u.regs 46 = 0 ∧ u.regs 47 = 0 ∧
    CheckTake 1 (btcdAMD64OpcodeCheckSigBase + 61)
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode)
      (word key.data.length) (sliceCapacity signature.byteSize sig.length key.opcode) u t

/-- The real CHECKSIG prologue and first nipN return the public key
and the predecessor depth, with the original header capacity. -/
theorem CheckSigCall.takeKey (call : CheckSigCall m sig h signature key v s)
    (code : CheckSigCode s.mem) :
    ∃ out, KeyTaken sig signature key s out := by
  obtain ⟨⟨_, _, _, _, _, _, c⟩, _, _, _, _, _, _, head, _, item⟩ := call
  have write : UserSpan permissions.writable checkFrame 1400 := writable (by decide) (by decide)
  have entry := checkFirst (f := s.flags) (fs := s.fsBase) code.handler.1 code.handler.2.1
    (missesText write code.handler.2.1) write (readable (by decide))
    (by rw [c.thread.1]; exact readable (by decide))
    (by rw [c.thread.1, code.guard]; decide) c.top c.receiver
  rw [← c.pc] at entry
  obtain ⟨_, u, path, pc, top, bp, thread, fs, lo, hi, arg, idx, mem⟩ := entry
  have keep : Framed s.mem u.mem checkFrame 1400 := mem.symm ▸ checkSaved_frame s
  have slice {x a b d : Word} (apart : DisjointRead checkFrame 1400 x 24)
      (slot : SliceAt s.mem x a b d) : SliceAt u.mem x a b d :=
    ⟨(keep _ _ (apart.field 0 8 (by decide))).trans slot.1,
      (keep _ _ (apart.field 8 8 (by decide))).trans slot.2.1,
      (keep _ _ (apart.field 16 8 (by decide))).trans slot.2.2⟩
  have image := code.nip
  obtain ⟨out, ret⟩ := checkTake (d := 1) (target := btcdAMD64OpcodeCheckSigBase + 61)
    ⟨Eval.preserve path image.1 image.2.1, image.2⟩ pc top bp (thread.trans c.thread.1)
    ((keep _ _ (separate (by decide) (by decide) (by decide))).trans code.guard) arg idx
    (slice (separate (by decide) (by decide) (by decide)) head) (by decide)
    (slice (separate (by decide) (by decide) (by decide)) item.header)
    (by rw [mem]; exact readLE_store64 ..) (by decide)
  exact ⟨out, u, path, pc, mem, fs, lo.trans c.zero.1, hi.trans c.zero.2, ret⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
