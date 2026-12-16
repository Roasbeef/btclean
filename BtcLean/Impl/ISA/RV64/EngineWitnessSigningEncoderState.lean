import BtcLean.Impl.ISA.RV64.EngineWitnessSigningEncoderFrame

/-!
  # The transaction encoder and its caller memory

  Checked claims:
  * The true target carries the installed transaction encoder.
  * The signing link, driver result and guard stay readable.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- These fields survive the method-word spill and both argument stores. -/
structure EncoderState (x g : State) : Prop where
  /-- The reserved ranges still contain all changes since driver entry. -/
  frame : TableFrame x.mem g.mem
  /-- Both the serializer group and the callback are still installed. -/
  linked : SigningSerial g.mem
  /-- The digest method images and descriptors remain available. -/
  methods : DriverImages g.mem
  /-- The goroutine's stack guard is unchanged. -/
  guard : readLE g.mem (0x6000 + 16) 8 = 0x7000
  /-- The older verifier link remains in the signing frame. -/
  saved : readLE g.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The original closure pointer is still saved by the driver. -/
  arg : readLE g.mem (driverSP + 144) 8 = x.regs 10
  /-- The digest address remains in its driver slot. -/
  ptr : readLE g.mem (driverSP + 96) 8 = hashPtr
  /-- The linked encoder is loaded at the received PC. -/
  code : Loaded live old g.mem g.pc btcdRV64TxEncode
    (TextAccess permissions g.pc btcdRV64TxEncode.size)

/-- The callback's changes preserve all executable ranges and the
original caller slots outside the callback argument area. -/
theorem EncoderCall.state (call : EncoderCall method f g)
    (start : CallbackAt tx i h sig method ptr e f) (state : TableState x e) :
    EncoderState x g := by
  have keep : TableFrame e.mem g.mem := start.call.mem ▸ call.lower
  have linked : SigningSerial g.mem := SigningSerial.after state.linked keep.kept
  refine ⟨call.fromDriver start state, linked, state.methods.after keep.kept,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)),
      start.call.mem, state.guard]
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)),
      start.call.mem, state.saved.2]
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)),
      start.call.mem, state.arg]
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)),
      start.call.mem, state.ptr]
  rw [call.pc]
  exact SigningSerial.encode linked

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
