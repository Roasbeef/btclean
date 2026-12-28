import BtcLean.Impl.ISA.X86.Chain.Go.Runtime

/-!
  # `wbMove` leaves the frame of its caller alone

  The contract of the runtime lets `wbMove` write to the 24 bytes above its return
  address, where a Go function may save its arguments. btcd keeps a block header there
  while it calls `wbMove`, so that contract loses the start of the header. The function
  in the binary does not write there.

  Checked claims: none. This module states an assumption about the Go runtime.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A `wbMove` that writes nothing that its caller can see. -/
structure QuietMove (G : Program) : Prop where
  /-- `wbMove` notes the pointers of the object at RBX and of the value at RCX. RAX has
  their type. -/
  move : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat),
    Ready G S r m [] [(r 3, n), (r 1, n)] G.deep 0 → Within S.I (r 0, 48) →
    readLE S.start (r 0) 8 = BitVec.ofNat 64 n → n ≤ 4096 → Shown (reads G.p) 8 (r 3, n) →
    Shown (reads G.p) 8 (r 1, n) →
    Leads G.p G.lib ⟨0x422780#64, r, f, m, fs⟩
      (Returned G ⟨0x422780#64, r, f, m, fs⟩ [] 0 fun _ _ => True)

end BtcLean.Impl.ISA.X86.Go
