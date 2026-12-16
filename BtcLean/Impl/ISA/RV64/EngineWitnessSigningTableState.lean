import BtcLean.Impl.ISA.RV64.EngineWitnessSigningTableFrame

/-!
  # The writer interface at the actual RV64 return site

  Checked claims:
  * The table identifies the same digest pointer type and installed method.
  * The callback, both outer links and digest pointer remain live.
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

/-- These are the writer interface, concrete digest pointer type,
dynamic table's zero hash word and entry of its only method. -/
def WriterWords (m : Memory) (atTable : Word) : Prop :=
  readLE m atTable 8 = btcdRV64WriterTypeBase ∧
  readLE m (atTable + 8) 8 = btcdRV64ShaDigestPointerTypeBase ∧
  readLE m (atTable + 16) 8 = 0 ∧ readLE m (atTable + 24) 8 = btcdRV64ShaWriteBase

/-- The original signing caller and the returned writer share one
memory snapshot with all the linked method images. -/
structure TableState (x e : State) : Prop where
  /-- Changes since the driver call are confined to the reserved ranges. -/
  frame : TableFrame x.mem e.mem
  /-- The serialized message methods remain installed. -/
  linked : SigningSerial e.mem
  /-- The digest methods and their types remain installed. -/
  methods : DriverImages e.mem
  /-- The goroutine's guard is unchanged. -/
  guard : readLE e.mem (0x6000 + 16) 8 = 0x7000
  /-- The driver's two outer return links remain readable. -/
  saved : readLE e.mem driverSP 8 = btcdRV64CalcSignatureHashBase + 502 ∧
    readLE e.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The incoming callback pointer is still saved. -/
  arg : readLE e.mem (driverSP + 144) 8 = x.regs 10
  /-- The digest is the actual pointer received by Reset. -/
  ptr : readLE e.mem (driverSP + 96) 8 = hashPtr
  /-- Reset's eight words and the rest of the empty digest remain. -/
  initial : HashInitial e.mem hashPtr
  /-- The writer table contains the digest's actual Write method. -/
  words : WriterWords e.mem writerPtr
  /-- Both argument spills identify this concrete lookup. -/
  spills : readLE e.mem (driverSP + 8) 8 = btcdRV64WriterAssertBase ∧
    readLE e.mem (driverSP + 16) 8 = btcdRV64ShaDigestPointerTypeBase

/-- For every permitted service response, the installed method and
the guard, two links, digest, closure and spills all agree. -/
theorem TableGrant.state (grant : TableGrant scratch d e) (state : HashState x d)
    (req : WriterRequest permissions z d)
    (initial : HashInitial d.mem hashPtr) (ptr : readLE d.mem (driverSP + 96) 8 = hashPtr) :
    TableState x e := by
  have frame := grant.frame state
  have saved := writerMemory_slots (d := d) (scratch := scratch) (dst := writerPtr)
    (by rw [state.caller.1]; exact separate (by decide) (by decide) (by decide))
    (by rw [state.caller.1]; exact separate (by decide) (by decide) (by decide))
  rw [← grant.mem, state.caller.1, req.args.1, req.args.2] at saved
  have keep := grant.touched state
  refine ⟨frame, SigningSerial.after state.linked keep.kept, state.methods.after keep.kept, ?_,
    ⟨saved.1.trans state.saved.1, ?_⟩, ?_, ?_, grant.initial state initial, ?_, saved.2⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [grant.read state, state.guard]
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [grant.read state, state.saved.2]
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [grant.read state, state.arg]
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [grant.read state, ptr]
  rw [grant.mem]
  exact req.fields state.methods.writer scratch writerPtr

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
