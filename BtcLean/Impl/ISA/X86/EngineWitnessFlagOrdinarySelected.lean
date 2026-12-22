import BtcLean.Impl.ISA.X86.EngineWitnessFlagOrdinary
import BtcLean.Impl.ISA.X86.EngineWitnessFlagWriterSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagEncoderSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagWireSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagTagSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagDigestSelected

/-!
  # The x86-64 caller of the ordinary signing path

  Each selected service reply connects to the next checked call.
  The callback and the final digest share the original signing state.

  Checked claims:
  * One execution of the entire ordinary path supplies the recorded return.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- Choosing the installed image for each scratch reply preserves the
signing frame through the filter, the wire writer and both hashes. -/
def OrdinarySelected (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat) (hash : List UInt8)
    (signature : Token) (method : UInt8) (u c : State) : Prop :=
  ∃ v t a b y z w x callback r g q exit atSum,
    SigningCut u v 107 ∧ SigningImages v.mem ∧ ConstructorView m v.mem flags i ∧
    TxFixture.BodyAt v.mem (window 0 + 8) i tx.body ∧ Core.Heap.Preserved live old 296 m v.mem ∧
    Filtered tx i hash signature method u v t a b ∧
    Cloned tx i hash signature method u a b y z m m m m ∧
    Edited tx i hash signature method u z w ∧
    WriterSelected m tx i hash signature method u w x callback r ∧
    EncoderSelected m tx i hash signature method u x r g q ∧
    WireSelected m tx i hash signature method (u.regs 0) q exit ∧
    TagSelected m tx i hash signature method (u.regs 0) q exit atSum ∧
    DigestSelected m tx i hash signature method u atSum c ∧
    ConstructorView m c.mem flags i ∧ TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
    Core.Heap.Preserved live old 296 m c.mem

/-- The selected signing execution returns its actual digest to the
continuation with the same constructor and transaction in memory. -/
theorem OrdinaryThrough.select {next : State → Prop}
    (path : OrdinaryThrough m flags tx i hash signature method u next) :
    ∃ c, OrdinarySelected m flags tx i hash signature method u c ∧ next c := by
  obtain ⟨v, t, a, b, cut, images, view, body, kept, filter, clones⟩ := path
  obtain ⟨y, z, w, clone, edit, build⟩ := clones m m m m
  obtain ⟨x, callback, r, writer, enc⟩ := build.select m
  obtain ⟨g, q, receive, wire⟩ := enc.select m
  obtain ⟨exit, bytes, tag⟩ := wire.select m
  obtain ⟨atSum, sent, sums⟩ := tag.select m
  obtain ⟨c, digest, finalView, finalBody, finalKept, post⟩ := sums.select m
  exact ⟨c, ⟨v, t, a, b, y, z, w, x, callback, r, g, q, exit, atSum,
    cut, images, view, body, kept, filter, clone, edit, writer, receive, bytes, sent,
    digest, finalView, finalBody, finalKept⟩, post⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
