import BtcLean.Impl.ISA.ShaStreamWrite
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionAt

/-!
  # The RV64 SHA writer request

  Checked claims:
  * The reached caller has a readable source and a disjoint digest.
  * The first slice fits the scratch allocation and the total count.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)

open BtcLean.Serialize

variable {link : Word} {prior payload : List UInt8}

/-- Conditions at the linked SHA-256 Write primitive in this caller.
The eight-byte spill words occupy offsets 8 through 39. The caller
supplies the actual grant for the source slice. All stack, code and
receiver accesses retain the original permissions. -/
structure ShaWriteRequest (link : Word) (prior payload : List UInt8) (s : State)
    (accesses : Permissions := permissions) : Prop where
  /-- The actual PC names the writer. -/
  pc : s.pc = btcdRV64ShaWriteBase
  /-- The linked implementation is present and executable. -/
  code : Loaded live old s.mem btcdRV64ShaWriteBase btcdRV64ShaWrite
    (TextAccess permissions btcdRV64ShaWriteBase btcdRV64ShaWrite.size)
  /-- The return address is supplied by the writer call. -/
  returnPC : s.regs 1 = link
  /-- The caller's stack pointer is aligned. -/
  aligned : (s.regs 2).toNat % 8 = 0
  /-- The goroutine pointer is retained. -/
  thread : s.regs 27 = 0x6000
  /-- The stack guard is intact and readable. -/
  guard : readLE s.mem (s.regs 27 + 16) 8 = 0x7000
  /-- The guard can be read as an aligned word. -/
  check : DataAccess permissions.readable (s.regs 27 + 16) 8
  /-- The actual frame needs 88 bytes below the incoming stack pointer. -/
  room : 0x7000 + 88 ≤ (s.regs 2).toNat
  /-- All caller spill words lie below the locking script. -/
  bound : (s.regs 2).toNat + 40 ≤ 0x9000
  /-- The callee has writable private scratch below the caller. -/
  scratch : Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000)
  /-- The four possible argument spills are writable. -/
  spills : Span permissions.writable (s.regs 2 + 8) 32
  /-- The first argument names the allocated digest. -/
  receiver : s.regs 10 = hashPtr
  /-- The caller supplies the readable and writable 120-byte record. -/
  access : Allocated permissions (bufferLive driverSP hashPtr) driverSP hashPtr 120
  /-- The incoming payload is readable. -/
  read : Span accesses.readable (s.regs 11) (s.regs 12).toNat
  /-- The slice is within its given capacity. -/
  count : (s.regs 12).toNat ≤ (s.regs 13).toNat
  /-- The source does not alias the receiver. -/
  separate : DisjointRead hashPtr 120 (s.regs 11) (s.regs 12).toNat
  /-- The argument stays above private scratch. -/
  lower : DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 11) (s.regs 12).toNat
  /-- The argument stays outside the four possible spills. -/
  upper : DisjointRead (s.regs 2 + 8) 32 (s.regs 11) (s.regs 12).toNat
  /-- The digest holds the stream accumulated so far. -/
  input : ShaStream.At s.mem (s.regs 10) prior
  /-- The argument bytes come from the actual incoming pointer and length. -/
  argument : ShaReply.argument s.mem (s.regs 11) (s.regs 12) = payload
  /-- The resulting byte count fits in the 64-bit field. -/
  fits : prior.length + payload.length < 2 ^ 64

/-- The version dispatch satisfies the real writer preconditions
with a four-byte payload and the initialized empty stream. -/
theorem VersionAt.request {v : UInt32} (state : VersionAt baseMem method v d t) :
    ShaWriteRequest (btcdRV64TxEncodeBodyBase + 136) [] (Codec.encode v) t := by
  obtain ⟨sp, g⟩ := state.call.caller
  obtain ⟨receiver, src, count, cap⟩ := state.call.args
  refine ⟨state.call.pc, state.methods.shaWrite, state.call.link, ?_, g, ?_, ?_, ?_,
    ?_, ?_, ?_, receiver, bufferSpace (by decide) (by decide) (by decide) (by decide), ?_,
    ?_, ?_, ?_, ?_, ShaStream.At.of_initial state.initial, state.argument, ?_⟩
  · rw [sp]; decide
  · rw [g]; exact state.guard
  · rw [g]; exact ⟨by decide, readable (by decide)⟩
  · rw [sp]; decide
  · rw [sp]; decide
  · rw [sp]; exact writable (by decide) (by decide)
  · rw [sp]; exact writable (by decide) (by decide)
  · rw [src, count]; exact readable (by decide)
  · rw [count, cap]; decide
  · rw [src, count]; exact separate (by decide) (by decide) (by decide)
  · rw [src, count, sp]; exact separate (by decide) (by decide) (by decide)
  · rw [src, count, sp]; exact separate (by decide) (by decide) (by decide)
  rw [show (Codec.encode v).length = 4 from encodeBitVecLE_length _ _]
  decide

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
