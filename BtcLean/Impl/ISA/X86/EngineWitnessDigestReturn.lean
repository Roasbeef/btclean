import BtcLean.Impl.ISA.X86.EngineWitnessRipemdReturn

/-!
  # The checked x86-64 return to opcodeHash160

  Checked claims:
  * Two overlapping vector pairs carry the actual twenty bytes to
    the opcode handler, which resumes at +103 with the original
    stack items in place.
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

variable {u t : State}

/-- The two copies in Hash160 first stage the digest above the SHA
message and then move it into the opcode handler's result area. -/
def throughTemp (heap : Memory) : Memory :=
  let middle := digestTransfer heap (hashFrame + 168) (hashFrame + 260)
  digestTransfer middle (hashFrame + 260) (hashFrame + 296)

/-- The linked Hash160 return delivered the result into opcodeHash160. -/
structure AfterHash (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u t ret : State) : Prop where
  /-- The original Hash160 caller obtained this state from a decoded RET. -/
  path : Returns permissions t (· = ret)
  /-- The caller resumes at its checked link. -/
  pc : ret.pc = btcdAMD64OpcodeHash160Base + 103
  /-- The handler's stack pointer now addresses the twenty result bytes. -/
  top : ret.regs 4 = hashFrame + 296
  /-- The saved handler base pointer is restored. -/
  base : ret.regs 5 = hashFrame + 392
  /-- The goroutine pointer and segment base remain live. -/
  thread : ret.regs 14 = 0x6000 ∧ ret.fsBase = 0
  /-- Both halves of XMM15 are still zero. -/
  zero : ret.regs 46 = 0 ∧ ret.regs 47 = 0
  /-- Only the temporary and output bytes are written. -/
  memory : ret.mem = throughTemp t.mem
  /-- The returned bytes are HASH160 of the actual second push. -/
  digest : DigestAt ret.mem (hashFrame + 296) key
  /-- The two script items, enclosing links and result allocation survive. -/
  held : RipemdLive m ret.mem sig signature key u

/-- The real Hash160 continuation moves the digest twice and returns
to the opcode handler, retaining both active script items. -/
theorem AfterRipemd.leave (start : AfterRipemd m sig signature key u out t)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    ∃ ret, AfterHash m sig signature key u t ret := by
  have image := start.held.data.caller
  have read : UserSpan permissions.readable hashFrame 448 := readable (by decide)
  have write : UserSpan permissions.writable hashFrame 448 := writable (by decide) (by decide)
  obtain ⟨_, mid, stage, pc, sp, temp, g, tls, z, z', mem⟩ :=
    stageHash (r := t.regs) (f := t.flags) (fs := t.fsBase) image.1 image.2.1 read write start.top
  rw [← start.pc] at stage
  have kept : RipemdLive m mid.mem sig signature key u := by
    rw [mem]
    exact start.held.move src _ (.inr (.inl rfl))
  have code := kept.data.caller
  obtain ⟨before, ret, path, decode, last, next, rsp, bp, th, fs, lo, hi, final⟩ :=
    leaveHash (r := mid.regs) (f := mid.flags) (fs := mid.fsBase) code.1 code.2.1
      read write sp temp kept.base kept.handler
  rw [← pc] at path
  refine ⟨ret, ⟨before, ret, stage.trans path, decode, last, rfl⟩, next, rsp, bp,
    ⟨th.trans (g.trans start.thread.1), fs.trans (tls.trans start.thread.2)⟩,
    ⟨lo.trans (z.trans start.zero.1), hi.trans (z'.trans start.zero.2)⟩, ?_, ?_, ?_⟩
  · rw [final, mem]
    rfl
  · rw [final, mem]
    exact (start.digest.transfer _).transfer _
  rw [final]
  exact kept.move src _ (.inr (.inr rfl))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
