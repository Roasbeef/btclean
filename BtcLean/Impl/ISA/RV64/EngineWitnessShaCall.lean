import BtcLean.Impl.ISA.RV64.EngineWitnessDigestEntry
import BtcLean.Impl.ISA.RV64.ExecuteShaFrame

/-!
  # The selected RV64 Hash160 call enters SHA-256

  Checked claims:
  * The linked prologue and trampoline run under the same checked
    permissions as the original hash caller.
  * Both links, the allocated result pointer and the original
    input header are available at the reached SHA-256 entry.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {t u : State}


/-- One checked trace enters the SHA-256 primitive with the selected key. -/
structure ShaCall (sig : List UInt8) (signature key : Script.Token) (t u : State) : Prop where
  /-- The trace starts at the actual Hash160 entry. -/
  path : CheckedTrace permissions t u
  /-- The PC is crypto/sha256.Sum256. -/
  pc : u.pc = btcdRV64Sha256Base
  /-- The link returns to the copy of the SHA-256 result. -/
  link : u.regs 1 = btcdRV64Hash160Base + 128
  /-- Hash160 occupies the 120 bytes below its caller. -/
  stack : u.regs 2 = hashBase old + 16
  /-- The goroutine pointer remains unchanged. -/
  thread : u.regs 27 = 0x6000
  /-- The slice points at the second scriptSig item. -/
  ptr : u.regs 10 = sliceBase 0xc000 signature.byteSize sig.length key.opcode
  /-- The length is the actual key length. -/
  len : u.regs 11 = word key.data.length
  /-- The capacity still belongs to the original slice. -/
  cap : u.regs 12 = sliceCapacity signature.byteSize sig.length key.opcode
  /-- The prologue makes just its two spills and result initialization. -/
  memory : u.mem = shaStores t.mem (hashBase old) (t.regs 1) (t.regs 10)
  /-- The stack pointer addresses the saved link to opcodeHash160. -/
  outer : readLE u.mem (u.regs 2) 8 = btcdRV64OpcodeHash160Base + 94
  /-- The input slice pointer is saved above the cleared result. -/
  spill : readLE u.mem (hashBase old + 168) 8 = u.regs 10
  /-- The allocated result pointer survives. -/
  result : readLE u.mem (hashBase old + 240) 8 = window 4
  /-- All 20 bytes of the stack return area are zero. -/
  cleared : ∀ j : Nat, j < 20 → u.mem (hashBase old + 144 + word j) = 0

/-- The same selected key reaches SHA-256 via the linked Hash160 routine
and its trampoline. The caller's original links and allocation survive. -/
theorem HashAt.toSha (run : HashAt m i sig h signature key t)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000)
    (jump : Loaded live old m btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline
      (TextAccess permissions btcdRV64Sha256TrampolineBase btcdRV64Sha256Trampoline.size)) :
    ∃ u, ShaCall sig signature key t u := by
  obtain ⟨⟨_, _, _, _, _, _, _, call⟩, kept, code, saved, _⟩ := run
  have stub := jump.after kept
  have room : (readLE t.mem (t.regs 27 + 16) 8).toNat < (hashBase old + 136).toNat := by
    rw [call.thread, kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide)),
      guard]
    decide
  obtain ⟨u, path, pc, link, stack, g, ptr, len, cap, mem⟩ :=
    invokeSha code.1 code.2.1 (outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      stub.1 stub.2.1 hashFrame.1 hashFrame.2 call.stack
      (by rw [call.thread]; exact ⟨by decide, readable (by decide)⟩) room
  rw [← call.pc] at path
  obtain ⟨outer, spill, _, result⟩ :=
    shaStores_saved t.mem (hashBase old) (t.regs 1) (t.regs 10)
  rw [call.stack, BitVec.add_assoc] at saved
  refine ⟨u, path, pc, link, stack, g.trans call.thread, ptr.trans call.ptr, len.trans call.len,
    cap.trans call.cap, mem, ?_, ?_, ?_, ?_⟩
  · rw [stack, mem, outer, call.link]
  · rw [mem, spill, ptr]
  · rw [mem, result]
    exact saved
  · rw [mem]
    exact shaStores_zero _ _ _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
