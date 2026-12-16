import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountWriter

/-!
  # The RV64 encoder enters the input count writer

  Checked claims:
  * The count, saved caller, working transaction and digest share one state.
  * The marker decision leaves the original base encoding and both outer links.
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

/-- All encoder fields needed after the count are live in this memory. -/
structure WireBody (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (m : Memory) : Prop where
  /-- The link and all eight incoming arguments retain their original values. -/
  saved : BodySlots m
  /-- The outer caller and recorded hash method are intact. -/
  slots : SerializerSlots method m
  /-- The deferred release still names the eight-byte allocation. -/
  active : ActiveDefer m
  /-- No marker was emitted. -/
  flag : readLE m (bodySP + 96) 8 = 0
  /-- The locking commitment has its original size. -/
  size : h.length = 20
  /-- The script pointer follows deletion on the measured signature. -/
  source : ptr = (if sig = h then deletionPtr else 0x9000)
  /-- The four copied arrays retain the original permissions. -/
  space : TxCopy.Buffers permissions tx.body
  /-- The same transaction still holds the signing edits. -/
  data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) m
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem m

/-- The witness flag store preserves the serializer's higher fields and
the original working data. The new state holds exactly the base flag. -/
theorem InputCountCall.context {n : Nat} (call : InputCountCall n u v)
    (state : VersionWritten baseMem method tx.body.version t u)
    (entry : SerializerBody baseMem tx i h sig method ptr b d) (limits : TxLimits tx.body)
    (data : SerializerData tx.body i method ptr
      (LegacyInputs.keyHashScript h sig entry.size) u.mem) :
    WireBody baseMem tx i h sig method ptr v.mem := by
  refine ⟨?_, ?_, call.version.active state.active, ?_, entry.size, entry.source, entry.space,
    call.version.encoder.transaction limits entry.size entry.source data,
    state.support.stack call.frame (by decide) (by decide)⟩
  · rw [call.mem]
    unfold BodySlots
    simp (disch := decide) only [DisjointRead.read_field]
    exact state.saved
  · have prev := state.slots
    constructor
    all_goals rw [call.frame _ _ (separate (by decide) (by decide) (by decide))]
    exacts [prev.link, prev.outer, prev.tx, prev.table, prev.receiver, prev.protocol,
      prev.mode, prev.tag]
  rw [call.mem, readLE_store64]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
