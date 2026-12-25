import BtcLean.Impl.ISA.KeyPathWitness
import BtcLean.Impl.ISA.TaprootSpent
import BtcLean.Impl.ISA.X86.EngineBase
import BtcLean.Impl.ISA.X86.EngineFetched
import BtcLean.Impl.ISA.X86.LoopArrival

/-!
  # The caller of btcd's NewEngine and Execute for a key spend on x86-64

  The caller passes a fetcher for the spent outputs and the cached hashes of the
  transaction. NewEngine asks the runtime for a table and the fetcher for the
  output that the signed input spends. All facts are about the memory before
  NewEngine runs, except for the answers of the runtime and of the fetcher.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.Taproot (Hashed SpentAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

/-- The inputs of Execute after a lookup. The entry of the signed input in the table at `q` is
an input besides the older ones. -/
def withCell (r : Nat → Word) (q : Word) (I : Word → Prop) (x : Word) : Prop :=
  I x ∨ Hits (cell r q, 8) x

/-- What the caller of a key spend, the linked program, the runtime and the fetcher provide until
NewEngine returns. The witness is at `wit`, and the fetcher answers with the output at `out`. The
heap has `room` bytes left when NewEngine returns, and the services of Execute accept messages of
`most` bytes. -/
structure KeyCaller (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra n rows row itab obj method out wit : Word) (items : List Item) (wcap most : Nat)
    (key sig : List UInt8) {i count : Nat}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length)
    (flags : Script.Flags) (ctx : SpendContext) : Prop extends
    EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_ flags
      ctx where
  /-- The rules of SegWit and Taproot are active. -/
  active : flags.witness = true ∧ flags.taproot = true
  /-- The program has 32 bytes. -/
  program : key.length = 32
  /-- The output script has an address, and so has every item of the witness with bytes. -/
  present : r 0 ≠ 0 ∧ ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0
  /-- What the lookup reads. -/
  look : LookupInput p live old m r n rows row itab obj method
  /-- The runtime allocates the table. -/
  tables : GivesTables p live respond old fs r f m n
  /-- The fetcher answers with the output at `out`. -/
  outputs : GivesOutputs p live respond old fs r f m n row obj method out
  /-- The slice of the witness in the signed input. -/
  slice : RV64.NewEngine.SliceAt m (Spend.TxRead.entry m (r 7 + 8) i + 64) wit
    (word items.length) (word wcap)
  /-- The items of the witness. The last one is the first one here. -/
  held : Witnessed p I m wit items
  /-- The witness is the signature, or the signature and an annex. -/
  shape : stripAnnex (items.map Item.bytes).reverse = [sig]
  /-- The services accept the lengths of the signature and of the annex. -/
  lengths : sig.length ≤ most ∧ ∀ x, annex? (items.map Item.bytes).reverse = some x →
    (Script.Sighash.serializeScriptCode x).length ≤ most
  /-- The cached hashes of the transaction. -/
  cached : Hashed (Seen p I) m (r 10) ctx.tx.body ctx.spentOutputs
  /-- Each input spends one output. -/
  spent : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length
  /-- The output at `out` is the one that the signed input spends. -/
  output : ∃ o, ctx.spentOutputs[i]? = some o ∧ SpentAt (Seen p I) m out o most
  /-- For every returned engine, the heap and the stack are ready for Execute. -/
  later : ∀ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m
      at_.script at_.cap (nativeWords r 1 key.length) n row obj method out q s →
    Loop.Arrival p H a (r 14) (withCell r q I) vm pair main alt s.mem ∧ room ≤ H.room s.mem

end BtcLean.Impl.ISA.X86.WitnessKeyPath
