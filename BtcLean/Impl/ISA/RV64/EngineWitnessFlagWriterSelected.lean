import BtcLean.Impl.ISA.RV64.EngineWitnessFlagWriter

/-!
  # The RV64 writer and table selection

  The selected writer connects the original signing frame to
  the serializer callback and its encoder entry.

  Checked claims:
  * For any scratch image, the writer supplies its recorded encoder state.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The selected writer connects the original signing frame to
the serializer callback and its encoder entry. -/
def WriterSelected (sample : Memory) (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u w x c r : State) : Prop :=
  ∃ k, SigningRequest w k ∧ ∃ g, SigningGrant sample k g ∧
    SigningHeld w.mem g.mem ∧ SigningPreimage tx i hash signature.data method g.mem ∧
    SigningWriter tx i hash signature.data method w g x ∧ SigningUpper u.mem x.mem ∧
    Core.Heap.Preserved live old 296 u.mem x.mem ∧
    ∃ d, HashRequest x d ∧ ∃ h l, HashGrant sample d h ∧ HashState x h ∧
      ResetReturn h l ∧ HashState x l ∧ readLE l.mem (driverSP + 96) 8 = hashPtr ∧
      ∃ p, WriterRequest permissions l p ∧ HashState x p ∧
        ∃ e, TableGrant sample p e ∧ TableState x e ∧
          CallbackAt tx i hash signature.data method (u.regs 10) e c ∧
          EncoderAt tx i hash signature.data method (u.regs 10) x c r ∧
          PoolImages r.mem

/-- For any scratch image, the writer supplies its recorded encoder state. -/
theorem WriterThrough.select (sample : Memory) {w : State}
    {next : State → State → State → Prop}
    (run : WriterThrough tx i hash signature method u w next) :
    ∃ x c r, WriterSelected sample tx i hash signature method u w x c r ∧ next x c r := by
  obtain ⟨k, h1, more1⟩ := run
  obtain ⟨g, x, h2, h3, h4, h5, h6, h7, d, h8, more2⟩ := more1 sample
  obtain ⟨h, l, h9, h10, h11, h12, h13, p, h14, h15, more3⟩ := more2 sample
  obtain ⟨e, c, r, h16, h17, h18, h19, h20, post⟩ := more3 sample
  exact ⟨x, c, r, ⟨k, h1, g, h2, h3, h4, h5, h6, h7, d, h8, h, l, h9, h10, h11, h12, h13, p, h14,
    h15, e, h16, h17, h18, h19, h20⟩, post⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
