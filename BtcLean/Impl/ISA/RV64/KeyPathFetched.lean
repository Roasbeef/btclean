import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.KeyPathBase

/-!
  # The premises of a Taproot key spend on btcd for RV64 with a fetcher

  The caller of NewEngine passes a fetcher for spent outputs. The constructor
  asks it for the output of the signed input, which btcd reads for a hash type
  with ANYONECANPAY. This record covers every hash type.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.Taproot (KeySpend)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

/-- NewEngine returned the engine `vm` for the Taproot output, with the answer
`out` of the fetcher in the table at `q`. -/
abbrev ReturnedWith (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap n row method out : Word)
    (q : Word) (t : State) : Prop :=
  ReturnedFetched p live respond old vm pair main alt r m script cap 1 (word 32) n row method out
    q t

/-- The premises of a call of NewEngine and Execute for a Taproot key spend with
a fetcher. The transaction has `n` inputs, `row` is the record of the
signed one, and the fetcher answers with the output at `out`. -/
structure KeyFetched (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth below e fee most : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit n rows' row method out : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (key sig : List UInt8) : Prop extends
    KeyBase p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness key
      sig where
  /-- The data that the lookup reads. -/
  look : LookupInput p live old m r n rows' row method
  /-- The runtime allocates the table. -/
  tables : GivesTables p live respond old r m n
  /-- The fetcher returns the output `out`. -/
  outputs : GivesOutputs p live respond old r m n row method out
  /-- The arguments of the key spend, in a memory that has the answer in its
  table. -/
  args : ∀ q, Allocated p live (NewEngine.lookup old) q (8 * n.toNat) →
    let filled := storeLE 8 m (cell r q) out
    KeySpend p (fun x => I x ∨ Inner (cell r q) 8 x) filled (askedWith filled r wit q n) ctx witness
        key sig most ∧
      readLE filled (TxRead.entry filled (r 13 + 8) ctx.index + 64) 8 = wit
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt q s, ReturnedWith p live respond old vm pair main alt r m at_.script
      at_.cap n row method out q s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x ∨ Inner (cell r q) 8 x) s.mem old (r 27) vm
        pair main depth ∧
      H.charge 9 + H.charge 24 + keyCost H fee (annex? witness) ≤ H.room s.mem ∧
      writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
