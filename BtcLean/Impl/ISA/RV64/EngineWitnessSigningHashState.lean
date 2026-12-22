import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashFrame

/-!
  # The allocated digest and retained signing caller

  Checked claims:
  * The request uses the same selected transaction.
  * Both saved links and the measured closure pointer survive allocation.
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

variable {k : State}

/-- The actual allocator caller sees both links and the original closure. -/
structure HashState (x y : State) : Prop where
  /-- The lower stack and digest record are the only changed regions. -/
  frame : HashFrame x.mem y.mem
  /-- The callback, driver and serializer are still mapped. -/
  linked : SigningSerial y.mem
  /-- The digest methods and writer cache remain available. -/
  methods : DriverImages y.mem
  /-- The goroutine retains its original stack guard. -/
  guard : readLE y.mem (0x6000 + 16) 8 = 0x7000
  /-- The driver stack and thread are live in their actual registers. -/
  caller : y.regs 2 = driverSP ∧ y.regs 27 = 0x6000
  /-- Both outer links are still saved in their respective frames. -/
  saved : readLE y.mem driverSP 8 = btcdRV64CalcSignatureHashBase + 502 ∧
    readLE y.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The actual spilled value is the incoming callback address. -/
  arg : readLE y.mem (driverSP + 144) 8 = x.regs 10

/-- The signing writer calls the installed hash driver with its original argument. -/
theorem SigningWriter.askOfLayout {source : Memory}
    (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (layout : SigningLayout source tx.body i input sig h) :
    ∃ k, HashRequest x k := by
  have keep := (ready.kept entry copied exit cut).trans writer.held.kept
  have images :=
    DriverImages.initial (driverPlacedIn layout.verifier)
  exact writer.request (site.runtime.after keep) (images.after (site.kept.trans keep))

/-- The selected signing path reaches the typed allocation request. -/
theorem SigningWriter.ask (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ k, HashRequest x k := by
  exact SigningWriter.askOfLayout writer site cut exit entry copied ready
    (.fixture site.tx unlock size input)

/-- Every scratch choice preserves the two saved links and callback. -/
theorem HashGrant.state (writer : SigningWriter tx i h sig method w b x)
    (req : HashRequest x k) (fresh : HashGrant scratch k y) :
    HashState x y := by
  have frame := fresh.frame req
  have link := writer.capture.2.2.2.1
  rw [writer.call.caller.1] at link
  have words := driverStack_words x.mem
  have kept := fresh.caller.2.2.2
  refine ⟨frame, SigningSerial.after writer.linked frame.kept, req.methods.after fresh.kept,
    (fresh.kept _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
      req.guard,
    ⟨fresh.caller.2.1.trans req.call.2.2.1, fresh.caller.2.2.1.trans req.call.2.2.2.1⟩,
    ⟨?_, ?_⟩, ?_⟩
  · rw [kept.read (bufferCaller (by decide) (by decide) (by decide)), req.mem]
    exact words.1
  · rw [kept.read (bufferCaller (by decide) (by decide) (by decide)), req.mem]
    exact words.2.1.trans link
  · rw [kept.read (bufferCaller (by decide) (by decide) (by decide)), req.mem]
    exact words.2.2.trans writer.call.arg.symm

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
