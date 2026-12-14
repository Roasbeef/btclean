import BtcLean.Impl.ISA.X86.EngineWitnessDigestTransfer

/-!
  # The checked x86-64 return to Hash160

  Checked claims:
  * Ripemd160 resumes from the Sum response and returns the exact
    twenty bytes to the linked Hash160 frame at +87.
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

variable {u s : State}

/-- The linked RIPEMD-160 return has delivered the key digest
to the start of the Hash160 frame. -/
structure AfterRipemd (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u out t : State) : Prop where
  /-- The terminal instruction of this segment is a decoded RET. -/
  path : Returns permissions out (· = t)
  /-- The next instruction is in Hash160 at the real link. -/
  pc : t.pc = btcdAMD64Hash160Base + 87
  /-- The caller's stack pointer now addresses the twenty result bytes. -/
  top : t.regs 4 = hashFrame + 168
  /-- The saved caller base pointer is restored. -/
  base : t.regs 5 = hashFrame + 280
  /-- The goroutine pointer and segment base remain live. -/
  thread : t.regs 14 = 0x6000 ∧ t.fsBase = 0
  /-- Both halves of XMM15 are still zero. -/
  zero : t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The wrapper wrote only its twenty-byte result. -/
  memory : t.mem = digestTransfer out.mem (methodBase + 44) (hashFrame + 168)
  /-- All bytes of the transferred digest match the original key. -/
  digest : DigestAt t.mem (hashFrame + 168) key
  /-- The selected script items, code and enclosing links remain live. -/
  held : RipemdLive m t.mem sig signature key u

/-- The linked wrapper reads the Sum result and delivers its twenty
bytes to the Hash160 caller before popping the original link. -/
theorem AfterSum.leave (result : AfterSum m sig signature key u s out)
    (call : SumCall key v s)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    ∃ t, AfterRipemd m sig signature key u out t := by
  have image := result.held.code.wrapper
  obtain ⟨_, rsp, _, g, tls, z, z', _⟩ := result.abi
  rw [call.top] at rsp
  obtain ⟨before, t, path, decode, last, pc, sp, bp, th, fs, lo, hi, mem⟩ :=
    leaveRipemd (r := out.regs) (f := out.flags) (fs := out.fsBase) image.1 image.2.1
      (readable (by decide)) (writable (by decide) (by decide)) rsp
      result.held.saved result.held.outer
  rw [← result.pc] at path
  have eq : methodBase + 184 = hashFrame + 168 := by decide
  rw [eq] at sp mem
  refine ⟨t, ⟨before, t, path, decode, last, rfl⟩, pc, sp, bp,
    ⟨th.trans (g.trans call.thread.1), fs.trans (tls.trans call.thread.2)⟩,
    ⟨lo.trans (z.trans call.zero.1), hi.trans (z'.trans call.zero.2)⟩, mem, ?_, ?_⟩
  · rw [mem]
    exact (result.localDigest call).transfer _
  rw [mem]
  exact result.held.move src _ (.inl rfl)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
