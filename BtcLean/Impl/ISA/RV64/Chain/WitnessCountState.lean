import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdScriptRV64
import BtcLean.Impl.ISA.BlockImages.BtcdSigOpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Now
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The state of btcd's GetWitnessSigOpCount on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function `GetWitnessSigOpCount` runs for a caller with the registers `u` and the memory
`start`. -/
structure WitnessCountState (G : Program) (S : Given) (u : Nat → Word) (start m : Memory) :
    Prop where
  /-- The jumps to other packages. -/
  jumps : Linked G.p BtcdJumpsRV64.image m
  /-- The tokenizer. -/
  tokens : Linked G.p BtcdSigOpsRV64.image m
  /-- The functions for scripts. -/
  code : Linked G.p BtcdScriptRV64.image m
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, [(u 2 + 8#64, 72)], 6 * G.fee, start⟩
    (u 2 + 18446744073709551560#64) (G.deep + 352)
    [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 72)]
    [(u 2 + 18446744073709551560#64, 56), (u 2 + 8#64, 72)] [] (6 * G.fee) m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551560#64, 56)
  /-- The place for the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 72)
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551560#64) 8 = u 1
  /-- It is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread

end BtcLean.Impl.ISA.RV64.Chain
