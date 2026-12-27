import BtcLean.Impl.ISA.X86.EngineLateOpened
import BtcLean.Impl.ISA.X86.EngineTaproot

/-!
  # A Taproot output if the caller passes no cached hashes on x86-64

  NewEngine finds the Taproot program and computes the hashes itself. It asks
  the fetcher for every spent output, and the signature hash reads all of them
  from the table that NewEngine made. btcd computes the hashes for Taproot only
  if an input with a regular outpoint spends a Taproot output. So the signed
  input must have a regular outpoint. This is so in every transaction that is no
  coinbase transaction.

  Checked claims:
  * The hashes and the table are what the signature hash of Taproot reads.
  * For every witness, Execute agrees with the full Script check on the engine
    that NewEngine returns, also with every signature cache that the checks allow.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SigHashes (NullPoint TapScript)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.Taproot (SpentAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.WitnessTap
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize

/-- What a caller without cached hashes provides for the output with the key `key` and a witness
that is not empty. The supplies of Execute cover the check of the witness, and the heap has `spare`
bytes for it. -/
def TaprootLate (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (fee : Fees)
    (I : Word → Prop) (m : Memory) (ctx : SpendContext) (items : List Item) (key : List UInt8)
    (base F need spare : Nat) : Prop :=
  (∀ y ∈ items, y.bytes ≠ [] → y.ptr ≠ 0) ∧
    (∀ input, ctx.tx.body.inputs.val[ctx.index]? = some input → ¬NullPoint input.prevout) ∧
      ∃ call extra most, 434 ≤ most ∧
        (∀ y ∈ items, y.bytes.length < 2 ^ 31 ∧
          (Script.Sighash.serializeScriptCode y.bytes).length + 1 ≤ most) ∧
        TaprootSupplies p lib H a fee I m ctx.tx.body base F need call extra most ∧
        TapscriptSupplies p lib H a fee I m ctx.tx.body base F need call extra most spare key
          (ctx.tx.inputWitness ctx.index) ∧
        taprootBudget H base call extra (ctx.tx.inputWitness ctx.index) ≤ spare

/-- What a caller without cached hashes provides for the output with the key `key`, a witness that
is not empty and the signature cache `sc`: the facts of `TaprootLate`, and the BIP340 check allows
the cache. -/
def TaprootLateWith (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (fee : Fees)
    (I : Word → Prop) (m : Memory) (ctx : SpendContext) (items : List Item) (key : List UInt8)
    (base F need spare : Nat) (sc : Word) : Prop :=
  (∀ y ∈ items, y.bytes ≠ [] → y.ptr ≠ 0) ∧
    (∀ input, ctx.tx.body.inputs.val[ctx.index]? = some input → ¬NullPoint input.prevout) ∧
      ∃ call extra most, 434 ≤ most ∧
        (∀ y ∈ items, y.bytes.length < 2 ^ 31 ∧
          (Script.Sighash.serializeScriptCode y.bytes).length + 1 ≤ most) ∧
        TaprootSupplies p lib H a fee I m ctx.tx.body base F need call extra most ∧
        TapscriptSupplies p lib H a fee I m ctx.tx.body base F need call extra most spare key
          (ctx.tx.inputWitness ctx.index) ∧
        taprootBudget H base call extra (ctx.tx.inputWitness ctx.index) ≤ spare ∧
        SigCache.TapCache p lib H (fee.stack + 128) most call I m sc

variable {p : Permissions} {lib : Library} {live I J : Word → Prop}
  {respond : State → Option State} {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word}
  {f : Flags} {old fs ra vm pair main alt script len cap wit q x : Word}
  {i count room more most wcap base F need spare : Nat} {fee : Fees} {items : List Item}
  {key : List UInt8} {flags : Script.Flags} {coins : List Coin} {tx : Tx} {input : TxIn}
  {coin : Coin} {hash : Bool} {g : ProgramWords} {ctx : SpendContext} {out : TxOut} {t : State}
  {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}

/-- Without a cache the facts of `TaprootLate` are enough. -/
theorem TaprootLate.nil (h : TaprootLate p lib H a fee I m ctx items key base F need spare) :
    TaprootLateWith p lib H a fee I m ctx items key base F need spare 0 :=
  have ⟨present, regular, call, extra, most, long, lengths, supplies, leaf, budget⟩ := h
  ⟨present, regular, call, extra, most, long, lengths, supplies, leaf, budget,
    SigCache.TapCache.none supplies.1.tools.verify.schnorr rfl⟩

/-- The record of an output for services with another limit. -/
private theorem resized {P : Word → Prop} {heap : Memory} {at_ : Word}
    (h : SpentAt P heap at_ out most) (short : 400 + out.scriptPubKey.code.val.length ≤ more) :
    SpentAt P heap at_ out more :=
  { h with
    short := by
      have size := congrArg (fun o : TxOut => o.scriptPubKey.code.val.length) h.held
      change (ShaReply.argument heap _ _).length = _ at size
      rw [ShaReply.argument, List.length_ofFn] at size
      exact (Nat.add_le_add_left (Nat.le_of_eq size) 400).trans short }

/-- The hashes and the table of NewEngine are what the signature hash reads. -/
theorem ReturnedLate.signs
    (R : ReturnedLate p H a I J room hash vm pair main alt r m script len cap g ctx.spentOutputs
      most ctx.tx.body q x t) (ordered : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (selected : ctx.tx.body.inputs.val[ctx.index]? = some input)
    (spent : ctx.spentOutputs[ctx.index]? = some out) (kind : TapScript out.scriptPubKey.code.val)
    (regular : ¬NullPoint input.prevout) (short : 434 ≤ more) :
    SignInputs p J t.mem ctx x (q, word ctx.spentOutputs.length) more := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp spent
  have fits := R.rows.cells.1
  have size : (word ctx.spentOutputs.length).toNat = ctx.spentOutputs.length :=
    Nat.mod_eq_of_lt (by omega)
  refine ⟨R.taproot _ _ _ selected spent kind regular, ordered, ?_, R.lined, R.rows.cell lt, _,
    spent, resized (R.rows.row _ lt) ?_⟩
  · dsimp only
    omega
  obtain ⟨program, long, eq⟩ := kind
  rw [eq]
  simpa [long] using short

/-- Execute gets what it needs for a Taproot output. -/
theorem EngineBase.returned_late
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ctx sc)
    (R : ReturnedLate p H a I J room false vm pair main alt r m at_.script
      (word ([] : List UInt8).length) at_.cap (nativeWords r 1 key.length) ctx.spentOutputs most
      ctx.tx.body q x t) (active : flags.witness = true ∧ flags.taproot = true)
    (size : key.length = 32) (w : WitnessArguments p I m r ctx wit items wcap)
    (present : ∀ y ∈ items, y.bytes ≠ [] → y.ptr ≠ 0) (enough : more ≤ room) :
    TapReturned p live I J respond H a more m r f old fs ra wit items wcap key at_ flags ctx vm pair
      main alt x (q, word ctx.spentOutputs.length) t sc where
  toEngineBase := h
  active := active
  program := size
  present := present
  slice := w.slice
  held := w.witness
  small := w.small
  rested := R.rested
  arrival := R.arrival
  wide := R.wide
  left := enough.trans R.left

/-- For every spend of a Taproot output, Execute agrees with the full Script check on the engine
with the hashes of NewEngine. The caller passes the signature cache `sc`, and the ECDSA check meets
its contract for the caches that `C` allows. -/
theorem EngineBase.taproot_lateBy
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ⟨coins.map Coin.output, i, tx⟩ sc)
    (R : ReturnedLate p H a I J room false vm pair main alt r m at_.script
      (word ([] : List UInt8).length) at_.cap (nativeWords r 1 key.length) (coins.map Coin.output)
      most tx.body q x t) (active : flags.witness = true ∧ flags.taproot = true)
    (size : key.length = 32) (g : TapSupplies p lib H a fee I m tx.body base F need)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items wcap)
    (late : items ≠ [] → TaprootLateWith p lib H a fee I m ⟨coins.map Coin.output, i, tx⟩ items key
      base F need spare sc) (enough : 34 * F + spare ≤ room)
    (rich : tapBudget H base (H.charge 24) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke t ra) := by
  by_cases blank : items = []
  · subst blank
    exact (h.returned_late R active size w (fun _ no => absurd no List.not_mem_nil)
      enough).empty_agreesBy g rich selected coined ordered left right w.same held checks
  obtain ⟨present, regular, call, extra, most', long, lengths, supplies, leaf, budget, cache⟩ :=
    late blank
  refine supplies.agreesBy (h.returned_late R active size w present enough) (fun _ => ?_)
    ⟨by omega, lengths⟩ leaf budget selected coined ordered left right w.same cache held checks
  exact R.signs (ctx := ⟨coins.map Coin.output, i, tx⟩) (out := coin.output)
    (by simpa using ordered) selected (by rw [List.getElem?_map, coined]; rfl)
    (by rw [right]; exact ⟨key, size, by
      simp [versionOneScript, Script.pushEncoding, size]⟩) (regular _ selected) long

/-- For every spend of a Taproot output, Execute agrees with the full Script check on the engine
with the hashes of NewEngine. -/
theorem EngineBase.taproot_late
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (R : ReturnedLate p H a I J room false vm pair main alt r m at_.script
      (word ([] : List UInt8).length) at_.cap (nativeWords r 1 key.length) (coins.map Coin.output)
      most tx.body q x t) (active : flags.witness = true ∧ flags.taproot = true)
    (size : key.length = 32) (g : TapSupplies p lib H a fee I m tx.body base F need)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items wcap)
    (late : items ≠ [] → TaprootLate p lib H a fee I m ⟨coins.map Coin.output, i, tx⟩ items key base
      F need spare) (enough : 34 * F + spare ≤ room)
    (rich : tapBudget H base (H.charge 24) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke t ra) :=
  h.taproot_lateBy R active size g w (fun blank => (late blank).nil) enough rich selected coined
    ordered left right (C := fun _ _ x => x = 0) (fun _ _ _ => rfl)
    fun K heap _ => (g.runtime.signing K heap).checks

end BtcLean.Impl.ISA.X86.NewEngine
