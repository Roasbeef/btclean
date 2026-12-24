import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactLive

/-!
  # Valid write requests from the RV64 count frame

  The low bytes of the helper frame are readable and disjoint from
  both the receiver and the scratch region of the next callee. The
  argument length is measured from those same bytes.

  Checked claims:
  * All five argument regions are readable and disjoint.
  * A measured argument within one such region and the retained
    state establish the full Write request.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {script bytes : List UInt8} {ret : Word} {n : Nat}

variable {chunk : List UInt8} {addr : Word}

/-- The SHA input is readable and disjoint from the two writable regions. -/
def CountSlice (nested : Bool) (addr : Word) (n : Nat) : Prop :=
  Span permissions.readable addr n ∧ DisjointRead context 104 addr n ∧
    DisjointRead 0x7000 ((countFrame nested).toNat - 0x7000) addr n

/-- Each first slice uses a single readable byte above the scratch area. -/
theorem first_slice (n : Nat) : CountSlice nested (firstSlot n nested) (firstChunk n).length := by
  rw [first_length, firstSlot]
  split_ifs <;> cases nested <;> exact ⟨readable (by decide), away (by decide), away (by decide)⟩

/-- Each payload slice uses a readable aligned argument above the scratch area. -/
theorem payload_slice (n : Nat) :
    CountSlice nested (payloadSlot n nested) (payloadChunk n).length := by
  rw [payloadChunk, CompactSize.encodeFixedWidth_length, payloadSize, payloadSlot]
  split <;> cases nested <;> exact ⟨readable (by decide), away (by decide), away (by decide)⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached helper state, exact argument and executable link meet
every condition of the signing write service. -/
theorem CompactLive.request (h : CompactLive nested s bytes t)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : t.pc = coreRV64Sha256WriteBase) (link : t.regs 1 = ret)
    (accessLink : TextAccess permissions ret 2)
    (ctx : t.regs 10 = context) (ptr : t.regs 11 = addr)
    (len : (t.regs 12).toNat = chunk.length) (fits : bytes.length + chunk.length < 2 ^ 64)
    (slice : CountSlice nested addr chunk.length)
    (arg : ShaReply.argument t.mem addr (t.regs 12) = chunk) :
    Request bytes chunk ret t := by
  refine ⟨pc, writeText (h.changes.parent.writes.image image) size, ⟨link, accessLink⟩, ctx,
    ⟨readable (by decide), writable (by decide) (by decide), by decide⟩, h.stream,
    ⟨len, fits⟩, ?_, ?_, ?_⟩
  · rw [ptr]
    exact ⟨slice.1, arg⟩
  · rw [h.top]
    cases nested <;>
      exact ⟨by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩
  rw [ptr, h.top]
  exact ⟨slice.2.1, away (by cases nested <;> decide), slice.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
