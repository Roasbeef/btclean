import BtcLean.Impl.ISA.X86.TapPathSupplies
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # What the linked program and the runtime provide for a key spend on x86-64

  Besides the parts for every Taproot output, a key spend needs
  verifyTaprootKeySpend, the signature hash and the calls of the BIP340 package.
  These facts are about the memory before NewEngine runs.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools spend)
open BtcLean.Impl.ISA.X86.WitnessTap (TapSupplies)

/-- What the linked program and the runtime provide for Execute on a key spend. A call of the
library in the check takes at most `call` bytes from the heap, and its message has at most `most`
bytes. -/
structure KeySupplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need call most : Nat) : Prop extends
    TapSupplies p lib H a f I m body base F need where
  /-- The code of verifyTaprootKeySpend. -/
  spend : Linked p I m (spend, btcdAMD64VerifyTaprootKeySpend)
  /-- The code and the services behind it. -/
  tools : BuildTools p lib H (f.stack + 8) I m f.stack call most
  /-- A call of the library may use at least two words of the stack. -/
  least : 16 ≤ f.stack

end BtcLean.Impl.ISA.X86.WitnessKeyPath
