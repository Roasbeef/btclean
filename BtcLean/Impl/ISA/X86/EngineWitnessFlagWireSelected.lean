import BtcLean.Impl.ISA.X86.EngineWitnessFlagWire

/-!
  # The x86-64 wire body return

  Selecting the same image for each service still gives each
  row its own indexed witness in the two wire walks.

  Checked claims:
  * The selected wire operations connect the version call and body return.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- Selecting the same image for each service still gives each
row its own indexed witness in the two wire walks. -/
def WireSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (ptr : Word) (q z : State) : Prop :=
  let version := Codec.encode tx.body.version
  ∃ d, VersionAt method tx.body.version q d ∧
    ShaWriteRequest (hashAccess permissions) (btcdAMD64TxEncodeBodyBase + 139) [] version d ∧
    ∃ l c, ShaWriteGrant sample (btcdAMD64TxEncodeBodyBase + 139) [] version d l ∧
      VersionWritten method tx.body.version q l ∧
      InputCountAt tx.body method q l c ∧
      ∃ y, CompactUpdate sample version inputCountSP
          (btcdAMD64TxEncodeBodyBase + 325) (inputCount tx.body method) c y ∧
        ∃ ctx : WireBody tx i hash signature.data method ptr q y.mem,
          WireWriter y.mem (SerializerInputs.bytes ctx.effective 0) ∧
          ∃ a, X86.CheckedTrace (hashAccess permissions) y a ∧
            InputCursor tx i hash signature.data method ptr q 0 a ∧
            ∃ b, InputWalk tx i hash signature.data method ptr q (fun _ _ => sample) 0 a b ∧
              InputsComplete tx i hash signature.data method ptr q b ∧
              ∃ e f, OutputCountSent tx i hash signature.data method ptr q sample b e ∧
                X86.CheckedTrace (hashAccess permissions) e f ∧
                OutputCursor tx i hash signature.data method ptr q 0 f ∧
                ∃ h, OutputWalk tx i hash signature.data method ptr q (fun _ _ => sample) 0 f h ∧
                  OutputsComplete tx i hash signature.data method ptr q h ∧
                  BodyUpdate tx i hash signature.data method ptr q sample h z ∧
                    BodyReturned tx i hash signature.data method ptr q z

/-- The selected wire operations connect the version call and body return. -/
theorem WireThrough.select (sample : Memory) {ptr : Word} {q : State}
    {next : State → Prop}
    (run : WireThrough tx i hash signature method ptr q next) :
    ∃ z, WireSelected sample tx i hash signature method ptr q z ∧ next z := by
  obtain ⟨d, h1, h2, more1⟩ := run
  obtain ⟨l, c, h3, h4, h5, more2⟩ := more1 sample
  obtain ⟨y, h6, ctx, h7, a, h8, h9, more3⟩ := more2 sample
  obtain ⟨b, h10, h11, more4⟩ := more3 (fun _ _ => sample)
  obtain ⟨e, f, h12, h13, h14, more5⟩ := more4 sample
  obtain ⟨h, h15, h16, more6⟩ := more5 (fun _ _ => sample)
  obtain ⟨z, h17, h18, post⟩ := more6 sample
  exact ⟨z, ⟨d, h1, h2, l, c, h3, h4, h5, y, h6, ctx, h7, a, h8, h9, b, h10, h11, e, f, h12, h13,
    h14, h, h15, h16, h17, h18⟩, post⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
