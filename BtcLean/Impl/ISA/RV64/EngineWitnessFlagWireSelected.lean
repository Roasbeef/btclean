import BtcLean.Impl.ISA.RV64.EngineWitnessFlagWire

/-!
  # The RV64 wire body return

  Selecting the same image for each service still gives each
  row its own indexed witness in the two wire walks.

  Checked claims:
  * The selected wire operations connect the version call and body return.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script
open BtcLean.Serialize
set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- Selecting the same image for each service still gives each
row its own indexed witness in the two wire walks. -/
def WireSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (ptr : Word) (x q z : State) : Prop :=
  let version := Codec.encode tx.body.version
  ∃ d, VersionAt x.mem method tx.body.version q d ∧
    ShaWriteRequest (btcdRV64TxEncodeBodyBase + 136) [] version d ∧
    ∃ l c, ShaWriteGrant sample (btcdRV64TxEncodeBodyBase + 136) [] version d l ∧
      VersionWritten x.mem method tx.body.version d l ∧
      InputCountCall (inputCount tx.body method) l c ∧
      WireBody x.mem tx i hash signature.data method ptr c.mem ∧
      WireWriter c.mem version ∧
      ∃ y, CompactUpdate sample version inputCountSP
          (btcdRV64TxEncodeBodyBase + 258) (inputCount tx.body method) c y ∧
        WireBody x.mem tx i hash signature.data method ptr y.mem ∧
        WireWriter y.mem (countStream tx.body method) ∧
        ∃ a, RV64.CheckedTrace permissions y a ∧
          InputCursor x.mem tx i hash signature.data method ptr 0 a ∧
          ∃ b, InputWalk x.mem tx i hash signature.data method ptr (fun _ _ => sample) 0 a b ∧
            InputsComplete x.mem tx i hash signature.data method ptr b ∧
            ∃ e f, OutputCountSent x.mem tx i hash signature.data method ptr sample b e ∧
              RV64.CheckedTrace permissions e f ∧
              OutputCursor x.mem tx i hash signature.data method ptr 0 f ∧
              ∃ h, OutputWalk x.mem tx i hash signature.data method ptr (fun _ _ => sample) 0 f h ∧
                OutputsComplete x.mem tx i hash signature.data method ptr h ∧
                BodyUpdate x.mem tx i hash signature.data method ptr sample h z ∧
                  BodyReturned x.mem tx i hash signature.data method ptr z

/-- The selected wire operations connect the version call and body return. -/
theorem WireThrough.select (sample : Memory) {ptr : Word} {x q : State}
    {next : State → Prop}
    (run : WireThrough tx i hash signature method ptr x q next) :
    ∃ z, WireSelected sample tx i hash signature method ptr x q z ∧ next z := by
  obtain ⟨d, h1, h2, more1⟩ := run
  obtain ⟨l, c, h3, h4, h5, h6, h7, more2⟩ := more1 sample
  obtain ⟨y, h8, h9, h10, a, h11, h12, more3⟩ := more2 sample
  obtain ⟨b, h13, h14, more4⟩ := more3 (fun _ _ => sample)
  obtain ⟨e, f, h15, h16, h17, more5⟩ := more4 sample
  obtain ⟨h, h18, h19, more6⟩ := more5 (fun _ _ => sample)
  obtain ⟨z, h20, h21, post⟩ := more6 sample
  exact ⟨z, ⟨d, h1, h2, l, c, h3, h4, h5, h6, h7, y, h8, h9, h10, a, h11, h12, b, h13, h14, e, f,
    h15, h16, h17, h, h18, h19, h20, h21⟩, post⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
