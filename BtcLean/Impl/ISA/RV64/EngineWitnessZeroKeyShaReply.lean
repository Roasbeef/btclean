import BtcLean.Impl.ISA.RV64.EngineWitnessShaEffect

/-!
  # A zero-length SHA-256 call on RV64

  The positive-input service requires at least one byte. The zero
  case has the same caller, output, spills and scratch arrangement.
  Its input and disjointness statements range over zero bytes, even
  when the slice pointer is nil.

  Checked claims:
  * Each such request receives a conforming SHA response for every
    choice of the callee's scratch memory.
  * The zero and positive service guards are disjoint.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The reached empty slice has the measured entry, caller and stack
and all permissions needed for the zero-length call. -/
structure ZeroKeyShaRequest (u : State) : Prop where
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
  /-- The actual slice has length zero. -/
  size : u.regs 11 = 0
  /-- The primitive reads the bytes in its actual argument slice. -/
  input : Span permissions.readable (u.regs 10) (u.regs 11).toNat
  /-- The callee can use scratch below the caller. -/
  scratch : Span permissions.writable 0x7000 shaScratch
  /-- The 32-byte result and three eight-byte argument slots are writable. -/
  output : Span permissions.writable (u.regs 2 + 8) 56
  /-- The source is outside the entire call area. -/
  apart : DisjointRead 0x7000 (shaScratch + 64) (u.regs 10) (u.regs 11).toNat

/-- Only the linked hash caller at length zero can obtain this
response. The output comes from the ordinary memory computation. -/
def zeroKeyShaReply (scratch : Memory) (u : State) : Option State :=
  if u.pc = btcdRV64Sha256Base ∧ u.regs 1 = btcdRV64Hash160Base + 128 ∧
      u.regs 2 = hashBase old + 16 ∧ u.regs 11 = 0 then
    some (resume u 0xdead (shaMemory scratch u))
  else none

variable {u : State}

/-- The existing positive service declines every zero-length request. -/
theorem ZeroKeyShaRequest.disjoint (req : ZeroKeyShaRequest u) (scratch : Memory) :
    shaReply scratch u = none := by
  simp [shaReply, req.size]

/-- Every zero-length request gets the same ABI and memory guarantees
as a nonempty call, even with arbitrary lower stack contents. -/
theorem ZeroKeyShaRequest.serve (req : ZeroKeyShaRequest u) (scratch : Memory) :
    ∃ back, zeroKeyShaReply scratch u = some back ∧ ShaReturned u back := by
  have reply : zeroKeyShaReply scratch u = some (resume u 0xdead (shaMemory scratch u)) :=
    ite_eq_left ⟨req.pc, req.link, req.stack, req.size⟩
  exact ⟨_, reply, shaStackReturned req.stack scratch
    (shaMemory_scratch scratch u) (shaArgs_framed u)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
