import BtcLean.Impl.ISA.X86.LeafTools
import BtcLean.Impl.ISA.X86.TapPathSupplies
import BtcLean.Impl.ISA.X86.TaprootSpendRun
import BtcLean.Impl.ISA.X86.TreeTools

/-!
  # What the linked program and the runtime provide for a script path on x86-64

  Besides the parts for every Taproot output, a script path needs the parser of
  the control block, the check of the commitment and the scan for OP_SUCCESS.
  These facts are about the memory before NewEngine runs.

  Checked claims:
  * The checks of a tapscript need no other parts of the program.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools TreeTools)
open BtcLean.Impl.ISA.X86.WitnessTap (TapSupplies)

/-- What the linked program and the runtime provide for Execute on a script path. A call of the
library in the check of the commitment takes at most `call` bytes from the heap, and its message
has at most `most` bytes. An error of the tokenizer takes at most `extra` bytes. -/
structure TreeSupplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need call extra most : Nat) :
    Prop extends
    TapSupplies p lib H a f I m body base F need where
  /-- The allocator and the parts of the signature check. -/
  build : BuildTools p lib H (f.stack + 8) I m f.stack call most
  /-- The check of the commitment. -/
  tree : TreeTools p lib H I m f.stack call most
  /-- ScriptHasOpSuccess. -/
  scan : Linked p I m (btcdAMD64ScanBase, btcdAMD64Scan)
  /-- The message and the object of an error. -/
  pay : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ extra
  /-- A call of the library may use at least one word of the stack. -/
  least : 8 ≤ f.stack

/-- The parts for the checks of a tapscript. -/
theorem TreeSupplies.leaf {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {f : Fees}
    {I : Word → Prop} {m : Memory} {body : TxBody} {base F need call extra most : Nat}
    (g : TreeSupplies p lib H a f I m body base F need call extra most) :
    LeafTools p lib H f.stack extra I m where
  user := g.between.user
  errors := g.image.error g.runtime
  next := g.between.code _ (by simp [PayToHash.texts])
  scan := g.scan
  parser := g.between.code _ (by simp [PayToHash.texts])
  tables := g.between.opcodes
  pay := g.pay

end BtcLean.Impl.ISA.X86.WitnessTree
