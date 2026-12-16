import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamVersion

/-!
  # The RV64 version write returns to the encoder

  Checked claims:
  * The writer consumes the version and returns four with a nil error.
  * Each private scratch choice retains the same buffer and live caller.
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

/-- The body resumes with the original arguments and the four-byte stream. -/
structure VersionWritten (baseMem : Memory) (method : UInt8) (v : UInt32) (t u : State) : Prop where
  /-- Control returns immediately after the dynamic call. -/
  pc : u.pc = btcdRV64TxEncodeBodyBase + 136
  /-- Both caller registers survive. -/
  caller : u.regs 2 = bodySP ∧ u.regs 27 = 0x6000
  /-- All four bytes were written with no error. -/
  result : u.regs 10 = 4 ∧ u.regs 11 = 0 ∧ u.regs 12 = 0
  /-- Caller reads outside the scratch, spill and hash regions are unchanged. -/
  frame : VersionEffect t.mem u.mem
  /-- The body keeps its link and all eight arguments. -/
  saved : BodySlots u.mem
  /-- The encoder preserves its caller and arguments. -/
  slots : SerializerSlots method u.mem
  /-- The buffer release is still armed. -/
  active : ActiveDefer u.mem
  /-- Serializer code is unchanged. -/
  linked : SigningSerial u.mem
  /-- The digest methods are still available. -/
  methods : DriverImages u.mem
  /-- The original channel and its linked helpers remain installed. -/
  pool : PoolImages u.mem
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem u.mem
  /-- The goroutine guard remains intact. -/
  guard : readLE u.mem (0x6000 + 16) 8 = 0x7000
  /-- The method pointer is still installed. -/
  table : readLE u.mem (writerPtr + 24) 8 = btcdRV64ShaWriteBase
  /-- The scratch buffer holds the original bytes. -/
  source : ShaReply.argument u.mem buffer 4 = Codec.encode v
  /-- The receiver represents exactly the version stream. -/
  stream : ShaStream.At u.mem hashPtr (Codec.encode v)

/-- Every private scratch choice for this writer invocation gives
the same initial prefix of the serialized transaction. -/
theorem VersionAt.written {v : UInt32} (state : VersionAt baseMem method v d t) (scratch : Memory) :
    ∃ u, ShaWriteGrant scratch (btcdRV64TxEncodeBodyBase + 136) [] (Codec.encode v) t u ∧
      VersionWritten baseMem method v t u := by
  obtain ⟨u, grant⟩ := state.request.grant scratch
  obtain ⟨sp, g⟩ := state.call.caller
  obtain ⟨receiver, src, count, _⟩ := state.call.args
  have frame := grant.frame
  rw [sp, receiver] at frame
  have held : VersionEffect t.mem u.mem := frame
  have kept := held.driver.kept
  refine ⟨u, grant, grant.pc, ⟨grant.caller.1.trans sp, grant.caller.2.trans g⟩,
    ⟨grant.result.1.trans count, grant.result.2⟩, held, held.saved state.saved,
    held.slots state.slots, held.active state.active, SigningSerial.after state.linked kept,
    state.methods.after kept, state.pool.after kept, state.support.after kept ?_, ?_, ?_, ?_, ?_⟩
  · intro x n lo hi
    have bound := hi.trans hashPtr.isLt.le
    exact held _ _ (separate (by decide) bound (.inl (le_trans (by decide) lo)))
      (separate (by decide) bound (.inl (le_trans (by decide) lo)))
      (separate (by decide) bound (.inr hi))
  · rw [held _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))]
    exact state.guard
  · rw [held _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))]
    exact state.table
  · rw [← src, ← count]
    exact grant.source
  rw [← receiver]
  exact grant.stream

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
