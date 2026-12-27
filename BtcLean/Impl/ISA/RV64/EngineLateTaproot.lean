import BtcLean.Impl.ISA.RV64.EngineLateReturned
import BtcLean.Impl.ISA.RV64.EngineTaprootCalled
import BtcLean.Impl.ISA.RV64.EngineTaprootEmpty

/-!
  # A Taproot output if the caller passes no cached hashes on RV64

  NewEngine finds the Taproot program and computes the hashes itself. It asks the fetcher for every
  spent output, and the signature hash reads all of them from the table that NewEngine made. btcd
  computes the hashes for Taproot only if an input with a regular outpoint spends a Taproot output.
  So the signed input must have a regular outpoint. This is so in every transaction that is no
  coinbase transaction.

  Checked claims:
  * `ReturnedLate.signs`: the hashes and the table are what the signature hash of Taproot reads.
  * `EngineCaller.taproot_late`: for every witness, Execute agrees with the full Script check on the
    engine that NewEngine returns.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SigHashes (NullPoint TapScript)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (Given SpentAt given_all)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

/-- What a caller without cached hashes provides for a Taproot output and a witness that is not
empty. -/
structure TaprootLate (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) (g sc : Word) (ctx : SpendContext) (items : List Item)
    (cost inner fee need big spare e call most more : Nat) : Prop
    extends TaprootTools p lib H I m g sc items cost inner fee need big spare e call most more where
  /-- The signed input has a regular outpoint. -/
  regular : ∀ input, ctx.tx.body.inputs.val[ctx.index]? = some input → ¬NullPoint input.prevout

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {space room left' i count need fee spare depth cost inner big e e' sum deep call most more most' :
    Nat}
  {m : Memory} {r : Nat → Word} {old ra vm pair main alt q x wit script len cap : Word}
  {sig pk key : List UInt8} {lib : Library} {flags : Script.Flags} {ctx : SpendContext} {t : State}
  {items : List Item} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {out : TxOut}
  {hash : Bool} {g : Fin 4 → Word}

/-- The record of an output for services with another limit. -/
private theorem resized {P : Word → Prop} {heap : Memory} {at_ : Word}
    (h : SpentAt P heap at_ out most') (short : 400 + out.scriptPubKey.code.val.length ≤ most) :
    SpentAt P heap at_ out most :=
  { h with
    short := by
      have size := congrArg (fun o : TxOut => o.scriptPubKey.code.val.length) h.held
      change (ShaReply.argument heap _ _).length = _ at size
      rw [ShaReply.argument, List.length_ofFn] at size
      exact (Nat.add_le_add_left (Nat.le_of_eq size) 400).trans short }

/-- The hashes and the table of NewEngine are what the signature hash reads. -/
theorem ReturnedLate.signs
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}
    (R : ReturnedLate p H a I J left' hash g vm pair main alt r m script len cap ctx.spentOutputs
      most' ctx.tx.body q x t)
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (ordered : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (selected : ctx.tx.body.inputs.val[ctx.index]? = some input)
    (spent : ctx.spentOutputs[ctx.index]? = some out) (kind : TapScript out.scriptPubKey.code.val)
    (regular : ¬NullPoint input.prevout) (short : 434 ≤ most) (type : UInt8) :
    Given p J t.mem ⟨x, type.toUInt32, r 13, r 14, q, word ctx.spentOutputs.length⟩ type ctx.index
      ctx.spentOutputs most := by
  have byte (y : Word) (seen : ISA.Multisig.Seen p I y) : t.mem y = m y := R.rested.same y seen.2
  have spans : Spend.TxRead.Spans (ISA.Multisig.Seen p J) t.mem (r 13) :=
    Legacy.spans_mono (fun y seen => ⟨seen.1, R.wide y seen.2⟩) (h.spans.kept byte)
  have body : Spend.TxRead.body t.mem (r 13) = ctx.tx.body :=
    (h.spans.body byte).trans h.body.1.symm
  have many : Spend.TxRead.count t.mem (r 13 + 8) = ctx.spentOutputs.length := by
    rw [ordered, ← body]
    exact Spend.TxRead.table_length.symm
  have cached := R.taproot _ _ _ selected spent kind regular
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp spent
  have fits := R.rows.cells.1
  have size : (word ctx.spentOutputs.length).toNat = ctx.spentOutputs.length :=
    Nat.mod_eq_of_lt (by omega)
  have index : r 14 = word ctx.index := h.body.2 ▸ at_.index
  rw [index]
  refine given_all type spans (Legacy.aligned_after byte h.spans h.lined)
    (h.sized.kept byte h.spans) (many ▸ lt) many.symm (body ▸ cached) ?_ R.lined (R.rows.cell lt)
    rfl (resized (R.rows.row _ lt) ?_) spent
  · rw [size]
    omega
  obtain ⟨program, long, eq⟩ := kind
  rw [eq]
  simpa [long] using short

/-- For every spend of a Taproot output, Execute agrees with the full Script check on the engine
with the hashes of NewEngine. -/
theorem EngineCaller.taproot_late
    {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length
      sig.length}
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (G : Supplies p lib H S V E tx.body depth cost inner e' sum fee need)
    (P : ProgramCaller p lib H V E I m r ⟨coins.map Coin.output, i, tx⟩ i wit items space e' sum
      inner need deep big)
    (A : items ≠ [] → ∃ e call most more, TaprootLate p lib H I m (r 27) (r 16)
      ⟨coins.map Coin.output, i, tx⟩ items cost inner fee need big spare e call most more ∧
        TaprootLong p lib H items fee need big spare call more)
    (stack : need + 256 ≤ a.depth) (rich : 4 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : sig = input.scriptSig.code.val) (right : pk = coin.output.scriptPubKey.code.val)
    (none' : sig = []) (found : witnessProgram? pk = some (1, key)) (size : key.length = 32)
    (active : flags.witness = true ∧ flags.taproot = true)
    (R : ReturnedLate p H a I J (10000 * fee + spare) false
      (words (word 1) (r 10 + 2) (word key.length) (r 12 + -2)) vm pair main alt r m at_.script
      (word sig.length) at_.cap (coins.map Coin.output) most' tx.body q x t) :
    Served p lib (Judged r old ra (scriptCheck flags coins i tx)) (invoke t ra) := by
  by_cases blank : items = []
  · subst blank
    exact h.runs_vacant G P stack rich ordered selected spent left right none' found size active
      R.rested R.arrival R.wide R.left
  obtain ⟨_, _, _, _, A, long⟩ := A blank
  have kind : TapScript coin.output.scriptPubKey.code.val := by
    have shape := (later_shape found (by decide)).1
    rw [size, right] at shape
    exact ⟨key, size, shape⟩
  exact h.runs_taproot G P A.toTaprootTools long stack ordered selected spent left right none' found
    size active R.rested R.arrival R.wide R.left (h.leaf_base R.rested R.arrival R.wide R.slice
      (fun type => R.signs h (by simpa using ordered) selected
        (by rw [List.getElem?_map, spent]; rfl) kind (A.regular _ selected)
          (by have := A.short.1; omega) type) A.short.1)

end BtcLean.Impl.ISA.RV64.NewEngine
