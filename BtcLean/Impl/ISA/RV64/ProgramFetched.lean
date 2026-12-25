import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.ProgramBase

/-!
  # The premises of a version zero spend on btcd for RV64 with a fetcher

  The caller of NewEngine passes a fetcher for spent outputs, as every caller in
  btcd does. The constructor asks it for the output of the signed input and
  keeps the answer in a table. Version zero never reads this table.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- NewEngine returned the engine `vm` for the witness program with `size`
bytes. The answer `out` of the fetcher is in the table at `q`. -/
abbrev ReturnedOutputs (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap : Word) (size : Nat)
    (n row method out q : Word) (t : State) : Prop :=
  ReturnedFetched p live respond old vm pair main alt r m script cap 0 (word size) n row method out
    q t

/-- The premises of a call of NewEngine and Execute for a witness program of
version zero with a fetcher. The transaction has `n` inputs, `row` is the record
of the signed one, and the fetcher answers with the output at `out`. Execute
takes at most `cost` from the heap. -/
structure ProgramFetched (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (S V E : Service) (depth e fee e' fee' k v : Nat) (op : UInt8)
    (items cost : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit wcap n rows row method out : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (digest : List UInt8) (flags : Script.Flags) (ctx : SpendContext) : Prop extends
    ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap at_
      digest flags ctx where
  /-- The data that the lookup reads. -/
  look : LookupInput p live old m r n rows row method
  /-- The runtime allocates the table. -/
  tables : GivesTables p live respond old r m n
  /-- The fetcher returns the output `out`. -/
  outputs : GivesOutputs p live respond old r m n row method out
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt q s, ReturnedOutputs p live respond old vm pair main alt r m at_.script
      at_.cap digest.length n row method out q s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x ∨ Inner (cell r q) 8 x) s.mem old (r 27) vm
        pair main depth ∧
      cost ≤ H.room s.mem ∧ writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
