import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBodyWriter

/-!
  # The RV64 signing caller and later byte allocation

  Checked claims:
  * The checked encoder entry supplies both outer links, method argument pair and result pointer.
  * The original allocator and byte type remain available above each measured write.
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

/-- The original driver, signer and runtime methods are above
the encoder's argument slots and below the hash receiver. -/
def CallerReads (m heap : Memory) : Prop :=
  ∀ {a : Word} {k : Nat}, driverSP.toNat ≤ a.toNat → a.toNat + k ≤ hashPtr.toNat →
    readLE heap a k = readLE m a k

/-- Every earlier loaded image in the caller interval remains installed. -/
theorem CallerReads.loaded (held : CallerReads m heap)
    {a : Word} {data : Array (BitVec 8)} {access : Prop}
    (low : driverSP.toNat ≤ a.toNat) (high : a.toNat + data.size ≤ hashPtr.toNat)
    (before : Loaded live old m a data access) : Loaded live old heap a data access := by
  refine ⟨?_, before.2⟩
  intro j hj
  have last := hashPtr.isLt
  have width : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have pos : (a + word j).toNat = a.toNat + (word j).toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have equal := held (a := a + word j) (k := 1) (by omega) (by omega)
  rw [readByte, readByte] at equal
  refine Eq.trans ?_ (before.1 j hj)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) equal

/-- The signing callback keeps both original argument spills, the
driver state, caller links, result slot and code for the next allocation. -/
structure WriterSupport (m : Memory) : Prop where
  /-- The linked allocator is executable. -/
  allocator : Loaded live old m btcdRV64MakeSliceBase btcdRV64MakeSlice
    (TextAccess permissions btcdRV64MakeSliceBase btcdRV64MakeSlice.size)
  /-- The byte descriptor is readable. -/
  byte : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span permissions.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)
  /-- The original caller spilled the dynamic table. -/
  table : readLE m (encoderSP + 72) 8 = writerPtr
  /-- Its second spill is the same SHA receiver. -/
  receiver : readLE m (encoderSP + 80) 8 = hashPtr
  /-- The driver kept its own receiver pointer above the scratch area. -/
  digest : readLE m (driverSP + 96) 8 = hashPtr
  /-- The driver returns to the measured signing routine. -/
  driver : readLE m driverSP 8 = btcdRV64CalcSignatureHashBase + 502
  /-- The signing continuation returns to the verifier. -/
  signer : readLE m signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The allocated digest destination is still recorded in the signing frame. -/
  result : readLE m (signingSP + 232) 8 = singlePtr

/-- The same caller interval suffices for every field and both images. -/
theorem WriterSupport.after (support : WriterSupport m) (held : CallerReads m heap) :
    WriterSupport heap := by
  refine ⟨held.loaded (by decide) (by decide +kernel) support.allocator,
    held.loaded (by decide) (by decide +kernel) support.byte, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [held (by decide) (by decide)]
  exacts [support.table, support.receiver, support.digest, support.driver, support.signer,
    support.result]

/-- A change below the driver's saved link preserves each caller resource. -/
theorem WriterSupport.stack {sp : Word} {n : Nat} (support : WriterSupport m)
    (frame : Framed m heap sp n) (high : sp.toNat + n ≤ driverSP.toNat) :
    WriterSupport heap :=
  support.after fun lo hi =>
    frame _ _ (separate (high.trans driverSP.isLt.le) (hi.trans hashPtr.isLt.le)
      (.inl (high.trans lo)))

/-- The earlier measured encoder, receive and allocation supply all
support fields after the body call, without an extra mapping assumption. -/
theorem BodyCall.support (call : BodyCall b d)
    (enc : EncoderAt tx i h sig method ptr x f g) (ask : ReceiveAt method g k)
    (state : ScratchAt method k b) : WriterSupport d.mem := by
  have frame := call.fromEncoder ask.call state
  have keep := state.frame.kept.trans call.kept
  refine ⟨(ask.support.after keep).allocator, (ask.runtime.after keep).byte, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [frame.read (by decide) (by decide)]
  exacts [enc.call.spills.1, enc.call.spills.2, enc.state.ptr, enc.call.saved,
    enc.state.saved, enc.output]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
