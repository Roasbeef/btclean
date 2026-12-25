import BtcLean.Impl.ISA.RV64.KeyPathBase

/-!
  # The premises of a Taproot key spend on btcd for RV64 without a fetcher

  A nil fetcher leaves the engine without the spent output, which btcd reads
  for a hash type with ANYONECANPAY. The field `args` therefore has no instance
  for such a signature.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner Tools)
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools KeySpend spend)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (Built verify)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- NewEngine returned the engine `vm` for the Taproot output with the locking
script at `r 10`. -/
def ReturnedKey (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap : Word)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond old vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    Built p live old vm pair m r script cap main alt 1 (r 10 + 2) (word 32) (r 12 + -2) t

/-- The premises of a call of NewEngine and Execute for a Taproot key spend
without a fetcher. -/
structure KeyEntry (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth below e fee most : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (key sig : List UInt8) : Prop extends
    KeyBase p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness key
      sig where
  /-- There is no fetcher. -/
  fetcher : r 9 = 0
  /-- The arguments of the key spend, among them the transaction. -/
  args : KeySpend p I m (asked m r wit) ctx witness key sig most
  /-- The witness belongs to the checked input. -/
  table : readLE m (TxRead.entry m (r 13 + 8) ctx.index + 64) 8 = wit
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s, ReturnedKey p live respond old vm pair main alt r m at_.script
      at_.cap s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main depth ∧
      H.charge 9 + H.charge 24 + keyCost H fee (annex? witness) ≤ H.room s.mem ∧
      writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
