import BtcLean.Impl.ISA.RV64.TapStart
import BtcLean.Impl.ISA.RV64.TreePathBase

/-!
  # The premises of a Taproot script path on btcd for RV64 without a fetcher

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (ReturnedKey)

/-- The premises of a call of NewEngine and Execute for a Taproot script path
without a fetcher. -/
structure TreeEntry (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth below e fee most more : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (witness rest : List (List UInt8))
    (key control tapscript : List UInt8) : Prop extends
    TreeBase p live I respond H depth below e fee most more m r old ra wit at_ flags witness rest
      key control tapscript where
  /-- There is no fetcher. -/
  fetcher : r 9 = 0
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s, ReturnedKey p live respond old vm pair main alt r m at_.script
      at_.cap s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main depth ∧
      H.charge 9 + H.charge 24 + treeCost H fee more control ≤ H.room s.mem ∧
      writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessTree
