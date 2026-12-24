import BtcLean.Impl.ISA.X86.ExecuteLocked
import BtcLean.Impl.ISA.X86.ExecutePushContext

/-!
  # The fields of btcd's x86-64 engine that a signature check reads
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

/-- The engine holds the arguments of NewEngine. The second script is active,
and no OP_CODESEPARATOR was executed. -/
structure CheckFields (vm pair : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The flags. -/
  flags : readLE heap vm 4 = ((r 8).truncate 32).zeroExtend 64
  /-- The eight words of the transaction. -/
  tx : ∀ k : Fin 8, readLE heap (vm + 8 + BitVec.ofNat 64 (8 * k.val)) 8 =
    readLE m (r 7 + BitVec.ofNat 64 (8 * k.val)) 8
  /-- The index of the input. -/
  index : readLE heap (vm + 72) 8 = r 6
  /-- The signature cache. -/
  cache : readLE heap (vm + 88) 8 = r 9
  /-- The two scripts. -/
  scripts : readLE heap (vm + 128) 8 = pair ∧ readLE heap (vm + 136) 8 = 2
  /-- The active script and the last OP_CODESEPARATOR. -/
  place : readLE heap (vm + 152) 8 = 1 ∧ readLE heap (vm + 168) 8 = 0
  /-- There is no witness program and no Taproot context. -/
  legacy : readLE heap (vm + 392) 8 = 0 ∧ readLE heap (vm + 424) 8 = 0
  /-- The locking script. -/
  locking : SliceAt heap (pair + 24) (r 0) (r 3) (r 1)

end BtcLean.Impl.ISA.X86.Execute
