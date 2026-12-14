import BtcLean.Impl.ISA.RV64.EngineWitnessShaEntry
import BtcLean.Impl.ISA.ShaReply

/-!
  # Permissions at the reached RV64 SHA-256 boundary

  The primitive can use stack storage down to the existing guard.
  Its result and the three incoming slice spills occupy 56 bytes
  above the caller's saved link.

  Checked claims:
  * Each selected input supplies the actual address and length,
    readable input bytes and writable stack regions.
  * The data slice is outside both the output and the lower scratch.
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


/-- The maximum lower scratch length ends just below the hash caller's SP. -/
def shaScratch : Nat := (hashBase old + 16).toNat - 0x7000

/-- The primitive's actual ABI, data access and stack permissions hold. -/
structure ShaRequest (u : State) : Prop where
  /-- The starting PC selects the pinned Sum256 routine. -/
  pc : u.pc = btcdRV64Sha256Base
  /-- The continuation belongs to the hash caller. -/
  link : u.regs 1 = btcdRV64Hash160Base + 128
  /-- The caller's stack frame is in place. -/
  stack : u.regs 2 = hashBase old + 16
  /-- The goroutine register is in place. -/
  thread : u.regs 27 = 0x6000
  /-- The full linked symbol is readable as executable text. -/
  image : Loaded live old u.mem btcdRV64Sha256Base btcdRV64Sha256
    (TextAccess permissions btcdRV64Sha256Base btcdRV64Sha256.size)
  /-- The source length is in the supported Script element range. -/
  size : 0 < (u.regs 11).toNat ∧ (u.regs 11).toNat ≤ 520
  /-- The primitive reads the bytes in its actual argument slice. -/
  input : Span permissions.readable (u.regs 10) (u.regs 11).toNat
  /-- The callee can use scratch below the caller. -/
  scratch : Span permissions.writable 0x7000 shaScratch
  /-- The 32-byte result and three eight-byte argument slots are writable. -/
  output : Span permissions.writable (u.regs 2 + 8) 56
  /-- The source is outside the entire call area. -/
  apart : DisjointRead 0x7000 (shaScratch + 64) (u.regs 10) (u.regs 11).toNat

/-- The selected caller satisfies the boundary using only the reached
registers, mapped image and the second unlocking item. -/
theorem ShaAt.request (run : ShaAt m i sig h signature key u) : ShaRequest u := by
  obtain ⟨⟨_, _, call⟩, data, image, pos, bound, len, input, _⟩ := run
  have length : (u.regs 11).toNat = key.data.length := by
    rw [len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨call.pc, call.link, call.stack, call.thread, image, ?_, ?_,
    writable (by decide) (by decide), ?_, ?_⟩
  · rw [length]
    exact ⟨pos, bound⟩
  · rw [length]
    exact input
  · rw [call.stack]
    exact writable (by decide) (by decide)
  rw [length, call.ptr]
  have view := data.second.2.2 pos
  exact outside (by decide) (by decide) view.backing view.outside

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
