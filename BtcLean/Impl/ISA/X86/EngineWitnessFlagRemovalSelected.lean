import BtcLean.Impl.ISA.X86.EngineWitnessFlagScriptCode

/-!
  # The x86-64 removal scan with selected allocations

  Both allocations use the same scratch image. The input signature,
  copy and scan stay linked to the script passed to the signer.

  Checked claims:
  * The selected removal exit belongs to the measured allocation path.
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

/-- The selected allocations connect the incoming CHECKSIG frame
to the end of the signature removal scan. -/
def RemovalSelected (sample : Memory) (hash : List UInt8) (signature : Script.Token)
    (j t : State) : Prop :=
  ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
    PatternSaved signature j k ∧ PatternCode k.mem ∧
    ∃ g o dest z1 z2 z3 a, BufferGrant patternAllocSP patternPtr
      (X86.Execute.patternLink signature.data.length) sample k g ∧
      PatternHeader signature g o ∧ PatternMove signature j o dest ∧
      PatternCopy signature.data dest z1 ∧ PatternOutput j signature.data z1 z2 ∧
      PatternFind j hash signature.data z2 z3 ∧
      findAndDelete (ShaReply.argument z3.mem (z3.regs 0) (z3.regs 3))
        (ShaReply.argument z3.mem (z3.regs 7) (z3.regs 6)) = keyHashCode hash signature.data ∧
      FindRequest z3 a ∧ ∃ b s,
        BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) sample a b ∧
        X86.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
        FindAt hash signature.data 0 0 [] false s ∧
        RemovalResult hash signature.data j s t

/-- The two selected allocation replies yield a recorded removal
return and its original continuation. -/
theorem RemovalScan.select (sample : Memory) {post : State → Prop}
    (run : RemovalScan hash signature j post) :
    ∃ t, RemovalSelected sample hash signature j t ∧ post t := by
  obtain ⟨l, k, call, request, saved, image, grants⟩ := run
  obtain ⟨g, o, dest, z₁, z₂, z₃, a, alloc, header, move, copy, output,
    find, code, ask, allocs⟩ := grants sample
  obtain ⟨b, s, fresh, enter, frame, entry, t, returned, rest⟩ := allocs sample
  exact ⟨t, ⟨l, k, call, request, saved, image, g, o, dest, z₁, z₂, z₃, a, alloc, header, move,
    copy, output, find, code, ask, b, s, fresh, enter, frame, entry, returned⟩, rest⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
