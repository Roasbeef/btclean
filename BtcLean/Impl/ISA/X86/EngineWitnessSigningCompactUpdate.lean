import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactKept

/-!
  # The complete count transmission

  Checked claims:
  * A checked call, one scoped SHA response and a checked RET append the measured bytes.
  * The prior writer, caller words and interface are retained for the next input.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- A completed count transmission uses the same checked entry, service
response and return, and has appended the encoded count to the stream. -/
structure CompactUpdate (scratch : Memory) (prior : List UInt8) (sp link : Word)
    (n : Nat) (s v : State) : Prop where
  /-- The actual caller supplies the count, slice, and writer. -/
  entry : CompactEntry sp link n s
  /-- The reached request and its service reply precede the selected RET. -/
  path : ∃ t u, CompactSend sp n s t ∧
    ShaWriteRequest (hashAccess permissions) (compactLink (word n)) prior
      (CompactSize.encode (UInt64.ofNat n)) t ∧
    ShaWriteGrant scratch (compactLink (word n)) prior
      (CompactSize.encode (UInt64.ofNat n)) t u ∧ CompactExit sp link s u v
  /-- The frame preserves the caller and copied transaction fields. -/
  frame : WireFrame s.mem v.mem (sp.toNat + 96)
  /-- The writer is ready for the next field. -/
  writer : WireWriter v.mem (prior ++ CompactSize.encode (UInt64.ofNat n))

/-- For every independent private stack, the live count call can
resume with its encoded payload appended to the prior stream. -/
theorem CompactEntry.transmit (entry : CompactEntry sp link n s)
    (ready : WireWriter s.mem prior) (fits : prior.length + 9 < 2 ^ 64) (scratch : Memory) :
    ∃ v, CompactUpdate scratch prior sp link n s v := by
  obtain ⟨t, sent⟩ := entry.send ready
  have writer := sent.writer entry ready
  have request := sent.request entry writer fits
  obtain ⟨u, reply⟩ := request.grant scratch
  obtain ⟨v, exit, live⟩ := sent.finish entry writer reply
  refine ⟨v, entry, ⟨t, u, sent, request, reply, exit⟩, ?_, live⟩
  obtain ⟨lo, hi⟩ := entry.room
  rw [exit.mem]
  exact (sent.kept entry).trans (wireKept (reply.effect sent.caller.1 sent.args.1)
    (by omega) (by omega) (by omega))

/-- The measured continuation and frame return with both error words nil. -/
theorem CompactUpdate.returned (update : CompactUpdate scratch prior sp link n s v) :
    v.pc = link ∧ v.regs 4 = sp + 8 + 48 ∧ v.regs 5 = s.regs 5 ∧ v.regs 14 = 0x6000 ∧
      v.fsBase = s.fsBase ∧ v.regs 46 = 0 ∧ v.regs 47 = 0 ∧
      v.regs 0 = 0 ∧ v.regs 3 = 0 := by
  obtain ⟨_, _, _, _, _, back⟩ := update.path
  obtain ⟨top, bp, g, fs, lo, hi⟩ := back.caller
  exact ⟨back.pc, top, bp, g, fs, lo, hi, back.result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
