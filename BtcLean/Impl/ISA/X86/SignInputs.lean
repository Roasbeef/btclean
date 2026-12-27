import BtcLean.Impl.ISA.LoopTapBase
import BtcLean.Impl.ISA.TaprootSpent
import BtcLean.Impl.ISA.X86.TapPathOpened
import BtcLean.Impl.ISA.X86.TapReturned

/-!
  # What the signature hash of Taproot reads after NewEngine on x86-64

  The engine refers to the transaction, to the hashes of the transaction and to the table of the
  spent outputs. The signature hash of Taproot gets its arguments from there. The caller of
  NewEngine passes the hashes, or NewEngine computes them.

  Checked claims:
  * The arguments are valid for every hash type.
  * The opcodes of a tapscript get all their inputs from the engine that NewEngine returns.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Taproot (Hashed SpentAt engineArgs given_all)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)

/-- The hashes at `x` belong to the transaction, and the table `o` has the output that the signed
input spends. The services of Execute accept messages of `most` bytes. -/
structure SignInputs (p : Permissions) (K : Word → Prop) (m : Memory) (ctx : SpendContext)
    (x : Word) (o : Word × Word) (most : Nat) : Prop where
  /-- The hashes of the transaction. -/
  cached : Hashed (Seen p K) m x ctx.tx.body ctx.spentOutputs
  /-- Each input spends one output. -/
  spent : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length
  /-- The table has an entry for the signed input. -/
  inside : ctx.index < o.2.toNat ∧ o.2.toNat < 2 ^ 63
  /-- The table is aligned. -/
  even : o.1.toNat % 8 = 0
  /-- The entry of the signed input. -/
  cell : Span (Seen p K) (o.1 + word (8 * ctx.index)) 8
  /-- It points to the output that the signed input spends. -/
  output : ∃ out, ctx.spentOutputs[ctx.index]? = some out ∧
    SpentAt (Seen p K) m (readLE m (o.1 + word (8 * ctx.index)) 8) out most

namespace SignInputs

variable {p : Permissions} {I J K : Word → Prop} {m heap : Memory} {ctx : SpendContext}
  {x vm pair main alt script len cap prog size wit : Word} {o : Word × Word} {most room : Nat}
  {hash : Bool} {r : Nat → Word} {s : State} {g : ProgramWords} {flags : Script.Flags}
  {key : List UInt8} {items : List Item} {annex : Option (List UInt8)}
  {sc : Word}

/-- The inputs stay valid if their bytes stay the same. -/
theorem kept (h : SignInputs p J m ctx x o most) (same : ∀ y, J y → K y ∧ heap y = m y) :
    SignInputs p K heap ctx x o most := by
  have seen : ∀ y, Seen p J y → Seen p K y ∧ heap y = m y :=
    fun y mem => ⟨⟨mem.1, (same y mem.2).1⟩, (same y mem.2).2⟩
  obtain ⟨out, own, prev⟩ := h.output
  refine ⟨h.cached.kept seen, h.spent, h.inside, h.even, h.cell.mono fun y mem => (seen y mem).1,
    out, own, ?_⟩
  rw [Spend.TxRead.Spans.keep (fun y mem => (seen y mem).2) h.cell]
  exact prev.kept seen

/-- The arguments of the signature hash for every hash type. -/
theorem args (h : SignInputs p K s.mem ctx x o most)
    (ret : Rested hash I vm pair main alt r x m script len cap s (some g) o)
    (opened : TapOpened p ctx flags vm prog size wit key items room K s.mem sc) (kind : UInt8) :
    Taproot.Given p K s.mem (engineArgs s.mem vm kind) kind ctx.index ctx.spentOutputs most := by
  have at16 : vm + 8 + 8 = vm + 16 := by rw [BitVec.add_assoc]; rfl
  have outs := ret.outputs
  have spend := opened.spend
  obtain ⟨out, own, prev⟩ := h.output
  have cached := h.cached
  rw [← ret.cached.1, spend.body] at cached
  have all := given_all (tx := vm + 8) (count := o.2) (prevs := o.1) kind spend.tx spend.lined
    spend.sized (by rw [at16]; exact spend.index.2)
    (by rw [h.spent, spend.body, Spend.TxRead.body_inputs]) cached h.inside h.even h.cell rfl prev
    own
  rw [← spend.index.1] at all
  unfold engineArgs
  rw [outs.1, outs.2.1]
  exact all

/-- What the opcodes of a tapscript read from the returned engine. -/
theorem base (h : SignInputs p K s.mem ctx x o most)
    (ret : Rested hash I vm pair main alt r x m script len cap s (some g) o)
    (opened : TapOpened p ctx flags vm prog size wit key items room K s.mem)
    (long : ∀ y, annex = some y → (Script.Sighash.serializeScriptCode y).length ≤ most)
    (large : 520 ≤ most) : TapBase p K s.mem vm ctx annex most where
  fixed := opened.fixed
  cache := opened.spend.cache
  tx := opened.spend.tx
  body := opened.spend.body
  long := long
  items := large
  given _ _ kind _ _ := h.args ret opened kind

end SignInputs

end BtcLean.Impl.ISA.X86.WitnessTap
