import BtcLean.Impl.ISA.X86.EngineWitnessShaResult
import BtcLean.Impl.ISA.X86.ExecuteRipemdFrame

/-!
  # The x86-64 RIPEMD-160 input after SHA-256

  Checked claims:
  * The reached Hash160 continuation passes the selected key's exact
    32-byte SHA-256 digest to the linked Ripemd160 routine.
  * The CALL pushes the +87 return address and preserves the outer
    links, original input pointer and destination allocation.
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

variable {u back : State}

/-- After the checked vector copy the RIPEMD-160 routine receives
the digest of the public key as a 32-byte slice. -/
structure RipemdCall (key : Script.Token) (u back t : State) : Prop where
  /-- The Hash160 caller runs from the SHA-256 return to this call. -/
  path : CheckedTrace permissions back t
  /-- The new PC selects the linked Ripemd160 routine. -/
  pc : t.pc = btcdAMD64Ripemd160Base
  /-- RSP addresses the pushed link. -/
  top : t.regs 4 = hashFrame + 160
  /-- RBP still addresses the saved base pointer. -/
  base : t.regs 5 = hashFrame + 280
  /-- The goroutine pointer and FS base are intact. -/
  thread : t.regs 14 = 0x6000 ∧ t.fsBase = 0
  /-- The Go ABI zero vector is unchanged. -/
  zero : t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The input slice starts at the copied digest. -/
  ptr : t.regs 0 = hashFrame + 228
  /-- The slice length and capacity are both 32. -/
  size : t.regs 3 = 32 ∧ t.regs 1 = 32
  /-- The entire input slice is readable. -/
  input : UserSpan permissions.readable (t.regs 0) 32
  /-- The four words and the CALL link account for every write. -/
  memory : t.mem = ripemdStores back.mem hashFrame
  /-- The continuation in Hash160 follows the CALL. -/
  link : readLE t.mem (t.regs 4) 8 = btcdAMD64Hash160Base + 87
  /-- The base pointer of the opcode handler remains saved. -/
  saved : readLE t.mem (hashFrame + 280) 8 = hashFrame + 392
  /-- The original link to the opcode handler is intact. -/
  outer : readLE t.mem (hashFrame + 288) 8 = btcdAMD64OpcodeHash160Base + 103
  /-- The saved key pointer is the original SHA-256 argument. -/
  spill : readLE t.mem (hashFrame + 320) 8 = u.regs 0
  /-- The result allocation remains available to the handler. -/
  result : readLE t.mem (hashFrame + 384) 8 = window 4
  /-- Every input byte is the corresponding byte of the key digest. -/
  digest : ∀ j (hj : j < (Sha256.sha256 key.data).length),
    t.mem (t.regs 0 + word j) = (Sha256.sha256 key.data)[j].toBitVec

/-- The linked caller copies the actual SHA-256 result into a readable
slice and passes it to the next primitive. -/
theorem AfterSha.invoke (prev : AfterSha m sig signature key u back) :
    ∃ t, RipemdCall key u back t := by
  obtain ⟨answer, data, bp, g, fs, lo, hi, saved, outer, spill, result, _⟩ := prev
  obtain ⟨_, t, path, pc, top, b, th, seg, l, hh, ptr, len, cap, mem⟩ :=
    invokeRipemd (f := back.flags) (fs := back.fsBase) (r := back.regs) (sp := hashFrame)
      data.caller.1 data.caller.2.1 (readable (by decide)) (writable (by decide) (by decide))
      answer.top
  rw [← answer.pc] at path
  obtain ⟨link, sa, ou, sp, rs⟩ := ripemdStores_saved back.mem hashFrame
  refine ⟨t, path, pc, top, b.trans bp, ⟨th.trans g, seg.trans fs⟩, ⟨l.trans lo, hh.trans hi⟩,
    ptr, ⟨len, cap⟩, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ptr]
    exact readable (by decide)
  · rw [top, mem]
    exact link
  · rw [mem]
    exact sa.trans saved
  · rw [mem]
    exact ou.trans outer
  · rw [mem]
    exact sp.trans spill
  · rw [mem]
    exact rs.trans result
  intro j hj
  have digest := answer.digest j hj
  rw [answer.top] at digest
  rw [ptr, mem]
  exact (ripemdStores_byte _ _ j (hj.trans_le (Sha256.sha256_length key.data).le)).trans digest

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
