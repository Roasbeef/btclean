import BtcLean.Impl.ISA.RV64.ProgramBase

/-!
  # The premises of a P2WPKH spend on btcd for RV64

  The caller passes a nil fetcher, so NewEngine makes no list of spent outputs.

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

/-- NewEngine returned the engine `vm` for the witness program at the end of
the locking script. -/
def ReturnedProgram (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (r : Nat → Word) (m : Memory) (script cap : Word) (n : Nat)
    (t : State) : Prop :=
  ∃ before, ViaStacks p live respond old vm pair main alt r m before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
    Built p live old vm pair m r script cap main alt 0 (r 10 + 2) (word n) (r 12 + -2) t

/-- The premises of a call of NewEngine and Execute for a witness program of
version zero without a fetcher. Execute takes at most `cost` from the heap. -/
structure ProgramEntry (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (S V E : Service) (depth e fee e' fee' k v : Nat) (op : UInt8)
    (items cost : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit wcap : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (digest : List UInt8) (flags : Script.Flags) (ctx : SpendContext) : Prop extends
    ProgramBase p live I respond H S V E depth e fee e' fee' k v op items m r old ra wit wcap at_
      digest flags ctx where
  /-- The caller passes no fetcher. -/
  bare : r 9 = 0
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt s, ReturnedProgram p live respond old vm pair main alt r m at_.script
      at_.cap digest.length s →
    Execute.World p H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main depth ∧
      cost ≤ H.room s.mem ∧ writerAssert.Cached p H s.mem

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
