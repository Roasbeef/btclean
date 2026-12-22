import BtcLean.Impl.ISA.RV64.EngineWitnessFlagScriptCode

/-!
  # The RV64 removal scan with selected allocations

  Both allocations use the same scratch image. The input signature,
  copy and scan stay linked to the script passed to the signer.

  Checked claims:
  * The selected removal exit belongs to the measured allocation path.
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

/-- The selected allocations connect the incoming CHECKSIG frame
to the end of the signature removal scan. -/
def RemovalSelected (sample : Memory) (hash : List UInt8) (signature : Script.Token)
    (j t : State) : Prop :=
  ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l ∧
  ∃ u v w y z f g,
    PatternAllocation sample signature.data l u ∧ PatternFilled j signature.data u v ∧
    PatternMove j signature.data v w ∧ PatternCopy signature.data w y ∧
    PatternOutput j signature.data y z ∧ PatternFind hash signature.data z f ∧
    findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
      (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode hash signature.data ∧
    FindRequest f g ∧
    ∃ b s, FindAllocation sample g b ∧
      RV64.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
      FindAt hash signature.data 0 0 [] false s ∧
      RemovalResult hash signature.data j s t

/-- The two selected allocation replies yield a recorded removal
return and its original continuation. -/
theorem RemovalScan.select (sample : Memory) {post : State → Prop}
    (run : RemovalScan hash signature j post) :
    ∃ t, RemovalSelected sample hash signature j t ∧ post t := by
  obtain ⟨k, l, call, request, grants⟩ := run
  obtain ⟨u, v, w, y, z, f, g, alloc, fill, move, copy, output,
    find, code, ask, allocs⟩ := grants sample
  obtain ⟨b, s, fresh, enter, frame, entry, t, returned, rest⟩ := allocs sample
  exact ⟨t, ⟨k, l, call, request, u, v, w, y, z, f, g, alloc, fill, move, copy, output,
    find, code, ask, b, s, fresh, enter, frame, entry, returned⟩, rest⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
