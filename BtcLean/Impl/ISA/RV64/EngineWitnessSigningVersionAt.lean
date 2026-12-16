import BtcLean.Impl.ISA.RV64.EngineWitnessSigningVersionFrame

/-!
  # The first RV64 SHA writer entry

  Checked claims:
  * The selected transaction supplies the measured source slice through the current grant.
  * The caller retains its saved frames, initialized digest and deferred release.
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

/-- The first dynamic writer call and its live caller context. -/
structure VersionAt (baseMem : Memory) (method : UInt8) (v : UInt32) (d t : State) : Prop where
  /-- The actual body entered the SHA writer through its method table. -/
  call : VersionCall v d t
  /-- The body arguments and return address are saved. -/
  saved : BodySlots t.mem
  /-- Both encoder links and the four-byte signing method are live. -/
  slots : SerializerSlots method t.mem
  /-- The same buffer is scheduled for release. -/
  active : ActiveDefer t.mem
  /-- The transaction methods remain installed. -/
  linked : SigningSerial t.mem
  /-- The hash methods and descriptors remain installed. -/
  methods : DriverImages t.mem
  /-- The original channel and its linked helpers remain installed. -/
  pool : PoolImages t.mem
  /-- The signing caller links and later allocation images survive. -/
  support : WriterSupport baseMem t.mem
  /-- The goroutine guard survives the prologue. -/
  guard : readLE t.mem (0x6000 + 16) 8 = 0x7000
  /-- The dynamic writer still holds this method. -/
  table : readLE t.mem (writerPtr + 24) 8 = btcdRV64ShaWriteBase
  /-- This receiver holds the entire initial digest. -/
  initial : HashInitial t.mem (t.regs 10)
  /-- The actual source bytes are the version's wire encoding. -/
  argument : ShaReply.argument t.mem (t.regs 11) (t.regs 12) = Codec.encode v

/-- The reached prologue and linked writer use the earlier scratch grant and
the initialized receiver from the same serializer call. -/
theorem SerializerBody.version (state : SerializerBody baseMem tx i h sig method ptr b d)
    (fresh : ScratchGrant scratch a b) :
    ∃ t, VersionAt baseMem method tx.body.version d t := by
  obtain ⟨t, call⟩ := state.versionCall fresh
  have frame := call.frame
  have kept := frame.kept
  refine ⟨t, call, call.saved, call.slots state.slots, frame.active state.active,
    SigningSerial.after state.linked kept, state.methods.after kept, state.pool.after kept,
    state.support.after kept (fun lo hi => frame.encoder.read (le_trans (by decide) lo)
      (hi.trans (by decide))),
    (frame _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans state.guard,
    ?_, ?_, call.argument⟩
  · rw [frame.encoder.read (by decide) (by decide), ← state.call.writer.1]
    exact state.words.2.2.2
  rw [call.args.1]
  exact frame.initial (state.call.writer.2 ▸ state.initial)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
