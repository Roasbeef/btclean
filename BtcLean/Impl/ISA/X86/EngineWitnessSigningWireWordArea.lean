import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordSend

/-!
  # The protected x86-64 word writer caller

  Checked claims:
  * The two-word effect preserves every caller word from the saved BP upward.
  * The writer still has the prior stream and can read the new four-byte payload.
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

variable {seq : Bool} {field : UInt32}

/-- A write confined to the scratch buffer leaves the whole active
stack and transaction unchanged. -/
theorem WireFrame.buffered (frame : Framed m heap buffer 8) (limit : Nat) :
    WireFrame m heap limit := by
  refine ⟨fun a k _ region => frame a k (region.storeField 384 8 (by decide)), ?_⟩
  intro a k _ high
  exact frame a k (separate (by decide) (high.trans hashPtr.isLt.le)
    (.inr (high.trans (by decide))))

/-- A smaller live portion of the caller remains protected as well. -/
theorem WireFrame.restrict {limit : Nat} (frame : WireFrame m heap n) (hi : n ≤ limit) :
    WireFrame m heap limit :=
  ⟨frame.driver, fun start stop => frame.upper (hi.trans start) stop⟩

/-- The direct stack store is confined to the nested return word. -/
theorem WireWordSend.push (send : WireWordSend p seq field s u) :
    Framed (storeLE 4 s.mem buffer (field.toBitVec.zeroExtend 64))
      u.mem (wireWordSP seq - 8) 8 := by
  rw [send.mem, wordPushed]
  exact fun _ _ gap => gap.read_store _ _

/-- The actual scratch and link stores preserve the prior SHA state. -/
theorem WireWordSend.writer (send : WireWordSend p seq field s u)
    (ready : WireWriter s.mem prior) : WireWriter u.mem prior :=
  (ready.fill (wireWord_frame _ _)).stack send.push
    (by cases seq <;> decide) (by cases seq <;> decide)

/-- Both nested writes preserve the saved BP, both caller arguments
and the original transaction. -/
theorem WireWordSend.kept (send : WireWordSend p seq field s u) :
    WireFrame s.mem u.mem (wireLimit seq) :=
  (WireFrame.buffered (wireWord_frame _ _) _).trans
    ((WireFrame.stack send.push (by cases seq <;> decide) (by cases seq <;> decide)).restrict
      (by cases seq <;> decide))

/-- The nested link does not change the encoded wire word. -/
theorem WireWordSend.bytes (send : WireWordSend p seq field s u) :
    ShaReply.argument u.mem (u.regs 3) (u.regs 1) = Codec.encode field := by
  have away : DisjointRead (wireWordSP seq - 8) 8 buffer 4 := by
    cases seq <;> exact separate (by decide) (by decide) (by decide)
  rw [send.args.2.1, send.args.2.2.1, ← wireWord_bytes s.mem field,
    ShaReply.argument, ShaReply.argument]
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (send.push.byte away j.isLt)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
