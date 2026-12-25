import BtcLean.Impl.ISA.X86.CoreTaprootHashing
import BtcLean.Script.Sighash.Taproot
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The state before the run of a tapscript on x86-64

  Checked claims:
  * The execution data has the annex and the leaf hash. The weight and the
    position of the last code separator are not set yet.
  * A slot holds the header of the tapscript and the next one the start index
    of its copy.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (tapscriptLeafVersion)
open BtcLean.Script.Sighash.Taproot (shaAnnex)
open BtcLean.Script.Taproot (tapLeafHash)
open ShaReply (argument)
open Witness

/-- The local variables before the run: three marks that are not set, the
number of items besides the annex, the size of the empty script and the
constants of the call. -/
def leafCells (C : ProgramCall) (n : Nat) : List (Word × Nat × Word) :=
  (561#64, 1, 0) :: (602#64, 1, 0) :: (648#64, 1, 0) :: (32#64, 8, word n) :: (140#64, 4, 0) ::
    C.cells

/-- The commitment holds and the leaf has the tapscript version. Besides the
annex there are `n` items, and `script` is the tapscript. -/
structure Leaf (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (fs vec src : Word) (C : ProgramCall) (mine : List (Word × Nat)) (k n : Nat)
    (annex : Option (List UInt8)) (script : List UInt8) (u : State) : Prop where
  /-- The registers. -/
  site : Site C fs vec src (programEntry + 2282) u
  /-- The result so far is true. -/
  result : readLE u.mem (C.sp + 56#64) 1 = 1
  /-- The execution data has its first two fields. -/
  checked : readLE u.mem (C.sp + 568#64) 1 = 1
  /-- The mark of the annex. -/
  present : readLE u.mem (C.sp + 569#64) 1 = if annex.isSome then 1 else 0
  /-- The hash of the annex. -/
  digest : ∀ a, annex = some a → argument u.mem (C.sp + 570#64) 32#64 = shaAnnex a
  /-- The leaf hash is set. -/
  marked : readLE u.mem (C.sp + 528#64) 1 = 1
  /-- The leaf hash. -/
  hash : argument u.mem (C.sp + 529#64) 32#64 = tapLeafHash tapscriptLeafVersion script
  /-- The header of the tapscript, the item before the control block. -/
  item : readLE u.mem (C.sp + 16#64) 8 = src + word (24 * (n - 2))
  /-- The copy of the tapscript starts at index 0. -/
  index : readLE u.mem (C.sp + 24#64) 8 = 0
  /-- The frame and the storage. -/
  frame : FrameState H S base start programShape C.sp C.rest mine k u.mem (leafCells C n) []

end BtcLean.Impl.ISA.X86.CoreTaproot
