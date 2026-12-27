import BtcLean.Impl.ISA.X86.EngineArguments
import BtcLean.Impl.ISA.X86.EngineFetcher
import BtcLean.Impl.ISA.X86.EngineTapscript
import BtcLean.Impl.ISA.X86.KeyPathEngine
import BtcLean.Impl.ISA.X86.TapPathEmptySpends
import BtcLean.Impl.ISA.X86.TreePathEngine

/-!
  # Every witness of a Taproot output in btcd on x86-64

  The witness of a Taproot output can be empty, or it is for the key path or for
  the script path. The caller of NewEngine gives the same facts in all three
  cases.

  Checked claims:
  * For every such spend, NewEngine returns an engine, and Execute agrees with
    the full Script check. This includes every tapscript, and also the spends
    of the script path that have a verdict before any script runs.
  * Execute agrees also on an engine with hashes that NewEngine computed.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend (earlyVerdict versionOneScript)
open BtcLean.Impl.ISA.Taproot (Hashed SpentAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Impl.ISA.X86.WitnessKeyPath
open BtcLean.Impl.ISA.X86.WitnessTap
open BtcLean.Impl.ISA.X86.WitnessTree
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Script.Taproot (annex? stripAnnex)
open BtcLean.Serialize

/-- What the linked program and the runtime provide for Execute on every spend of a Taproot output.
A call of the library in the check of the witness takes at most `call` bytes from the heap, and its
message has at most `most` bytes. An error of the tokenizer takes at most `extra` bytes. -/
def TaprootSupplies (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (f : Fees)
    (I : Word → Prop) (m : Memory) (body : TxBody) (base F need call extra most : Nat) : Prop :=
  KeySupplies p lib H a f I m body base F need call most ∧
    TreeSupplies p lib H a f I m body base F need call extra most

/-- The heap for the check of the witness, whatever path it is for. -/
def taprootBudget (H : GoHeap) (low call extra : Nat) (witness : List (List UInt8)) : Nat :=
  WitnessTap.tapBudget H low (H.charge 24 + keyCost H call (annex? witness) +
    treeCost H call extra ((stripAnnex witness).getLast?.getD []))

/-- What the caller provides for a spend of the Taproot output with the key `key`, besides the
witness and the fetcher. The answer of the fetcher is at `out`. -/
structure TaprootArguments (p : Permissions) (I : Word → Prop) (m : Memory) (r : Nat → Word)
    (ctx : SpendContext) (out : Word) (items : List Item) (most : Nat) : Prop where
  /-- Every item of the witness with bytes has an address. -/
  present : ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0
  /-- The services accept a message with one item, and no item has 2^31 bytes. -/
  lengths : 64 ≤ most ∧ ∀ x ∈ items, x.bytes.length < 2 ^ 31 ∧
    (Script.Sighash.serializeScriptCode x.bytes).length + 1 ≤ most
  /-- The cached hashes of the transaction. -/
  cached : Hashed (Multisig.Seen p I) m (r 10) ctx.tx.body ctx.spentOutputs
  /-- The output at `out` is the one that the signed input spends. -/
  output : ∃ o, ctx.spentOutputs[ctx.index]? = some o ∧ SpentAt (Multisig.Seen p I) m out o most

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap most spare base F need call extra : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}

/-- The supplies depend only on the inputs. -/
theorem TaprootSupplies.steady {J : Word → Prop} {heap : Memory} {body : TxBody}
    (g : TaprootSupplies p lib H a fee I m body base F need call extra most)
    (same : ∀ x, I x → J x ∧ heap x = m x) :
    TaprootSupplies p lib H a fee J heap body base F need call extra most := by
  have shared : TapSupplies p lib H a fee J heap body base F need := { g.1 with
    image := g.1.image.steady same
    between := g.1.between.steady same
    code := g.1.code.steady same }
  exact ⟨{ shared with
    spend := g.1.spend.steady same
    tools := g.1.tools.steady same
    least := g.1.least }, { shared with
    build := g.2.build.steady same
    tree := g.2.tree.steady same
    scan := g.2.scan.steady same
    pay := g.2.pay
    least := g.2.least }⟩

/-- The facts about the caller of a Taproot spend. It may leave more room in the heap. -/
theorem EngineBase.taproot {room more : Nat} {ctx : SpendContext}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ctx)
    (active : flags.witness = true ∧ flags.taproot = true) (size : key.length = 32)
    (some_ : r 0 ≠ 0)
    (F : Fetcher p live I respond H a more m r f old fs false at_.script 0 at_.cap n rows row itab
      obj method out) (enough : room ≤ more)
    (w : WitnessArguments p I m r ctx wit items wcap)
    (cache : r 10 ≠ 0) (present : ∀ x ∈ items, x.bytes ≠ [] → x.ptr ≠ 0) :
    TapCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit items
      wcap key at_ flags ctx where
  toEngineBase := h
  active := active
  program := size
  present := ⟨some_, present⟩
  look := F.look
  tables := F.tables.gives
  outputs := F.outputs.gives
  slice := h.body.2 ▸ w.slice
  held := w.witness
  small := w.small
  hashes := cache
  later := fun _ _ _ _ _ _ ret =>
    (F.later _ _ _ _ _ _ _ ret.lookedUp).imp_right enough.trans

/-- The bytes of an item of the witness are not too long. -/
private theorem item_short {x : List UInt8} (short : ∀ y ∈ items, y.bytes.length < 2 ^ 31 ∧
      (Script.Sighash.serializeScriptCode y.bytes).length + 1 ≤ most)
    (mem : x ∈ (items.map Item.bytes).reverse) :
    x.length < 2 ^ 31 ∧ (Script.Sighash.serializeScriptCode x).length + 1 ≤ most := by
  obtain ⟨y, own, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  exact short y own

/-- For every spend of a Taproot output, Execute agrees with the full Script check on every engine
that NewEngine returns. The signature hash reads its inputs only if there is a witness. -/
theorem TaprootSupplies.agrees {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State} (g : TaprootSupplies p lib H a fee I m tx.body base F need call extra most)
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s)
    (sign : items ≠ [] → SignInputs p J s.mem ⟨coins.map Coin.output, i, tx⟩ x o most)
    (lengths : 64 ≤ most ∧ ∀ y ∈ items, y.bytes.length < 2 ^ 31 ∧
      (Script.Sighash.serializeScriptCode y.bytes).length + 1 ≤ most)
    (leaf : TapscriptSupplies p lib H a fee I m tx.body base F need call extra most spare key
      (tx.inputWitness i))
    (rich : taprootBudget H base call extra (tx.inputWitness i) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  by_cases blank : items = []
  · subst blank
    refine h.empty_agrees g.1.toTapSupplies ?_ selected coined ordered left right witness
    unfold taprootBudget WitnessTap.tapBudget at rich
    unfold WitnessTap.tapBudget
    omega
  have sign := sign blank
  rw [witness] at rich leaf
  unfold taprootBudget WitnessTap.tapBudget at rich
  have item {x : List UInt8} := item_short (x := x) lengths.2
  have annex : ∀ y, annex? (items.map Item.bytes).reverse = some y →
      (Script.Sighash.serializeScriptCode y).length ≤ most :=
    fun y mem => (item (annex_mem mem)).2.trans' (Nat.le_succ _)
  rcases taproot_paths (items.map Item.bytes).reverse with none | ⟨sig, one⟩ |
      ⟨control, script, inputs, split⟩
  · exact absurd (by simpa using none) blank
  · have some_ : sig ∈ (items.map Item.bytes).reverse := stripped_mem (by rw [one]; simp)
    refine key_agrees h sign g.1 one ?_ annex ?_ selected coined left right witness
      (SigCache.TapCache.none g.1.tools.verify.schnorr rfl) (C := fun _ _ x => x = 0)
      (fun _ _ _ => rfl) fun K heap _ => (g.1.runtime.signing K heap).checks
    · have := (item some_).2
      unfold Script.Sighash.serializeScriptCode at this
      rw [List.length_append] at this
      omega
    unfold keyBudget WitnessTap.tapBudget
    omega
  · have mem : script ∈ (items.map Item.bytes).reverse := stripped_mem (by
      rw [← List.mem_reverse, split]
      simp)
    cases early : earlyVerdict key control script with
    | none =>
      obtain ⟨R, supplies, weight, budget, crowd⟩ := leaf control script inputs split early
      exact supplies.agrees h sign annex split early ⟨(item mem).1, lengths.1, (item mem).2⟩ weight
        budget crowd selected coined ordered left right witness
    | some ok =>
    refine g.2.agrees h split early ⟨(item mem).1, lengths.1, (item mem).2⟩ ?_ selected coined
      ordered left right witness
    have last : (stripAnnex (items.map Item.bytes).reverse).getLast?.getD [] = control := by
      rw [← List.head?_reverse, split]
      rfl
    rw [last] at rich
    unfold WitnessTap.tapBudget
    omega

/-- For every spend of a Taproot output, NewEngine returns an engine, and Execute agrees with the
full Script check. -/
theorem TaprootSupplies.spends
    (g : TaprootSupplies p lib H a fee I m tx.body base F need call extra most)
    (h : TapCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit items wcap key at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (t : TaprootArguments p I m r ⟨coins.map Coin.output, i, tx⟩ out items most)
    (leaf : TapscriptSupplies p lib H a fee I m tx.body base F need call extra most spare key
      (tx.inputWitness i))
    (rich : taprootBudget H base call extra (tx.inputWitness i) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have signs : SignCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj
      method out wit items wcap most key at_ flags ⟨coins.map Coin.output, i, tx⟩ := { h with
    annex := fun x mem => (item_short t.lengths.2 (annex_mem mem)).2.trans' (Nat.le_succ _)
    cached := t.cached
    spent := by simpa using ordered
    output := t.output }
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  exact ⟨vm, pair, main, alt, q, s, ret, g.agrees (h.returned ret) (fun _ => signs.signs ret)
    t.lengths leaf rich selected coined ordered left right witness⟩

/-- What a spend of the Taproot output with the key `key` needs besides the arguments for every
witness. The caller passes a fetcher. The supplies of Execute cover the check of the witness, and
the heap has `spare` bytes for it. -/
def TaprootSpend (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (fee : Fees) (room : Nat)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap : Word) (ctx : SpendContext)
    (items : List Item) (key : List UInt8) (base F need spare : Nat) : Prop :=
  ∃ n rows row itab obj method out call extra most,
    Fetcher p live I respond H a room m r f old fs false script 0 cap n rows row itab obj method
        out ∧
      TaprootSupplies p lib H a fee I m ctx.tx.body base F need call extra most ∧
      TaprootArguments p I m r ctx out items most ∧
      TapscriptSupplies p lib H a fee I m ctx.tx.body base F need call extra most spare key
        (ctx.tx.inputWitness ctx.index) ∧
      taprootBudget H base call extra (ctx.tx.inputWitness ctx.index) ≤ spare

/-- For every spend of a Taproot output, NewEngine returns an engine, and Execute agrees with the
full Script check. -/
theorem EngineBase.taproot_spends {room : Nat}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (active : flags.witness = true ∧ flags.taproot = true) (size : key.length = 32)
    (some_ : r 0 ≠ 0) (cache : r 10 ≠ 0)
    (t : TaprootSpend p lib live I respond H a fee room m r f old fs at_.script at_.cap
      ⟨coins.map Coin.output, i, tx⟩ items key base F need spare) (enough : 34 * F + spare ≤ room)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items wcap)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key) :
    ∃ vm pair main alt s g, Created false p live respond old fs vm pair main alt r f m at_.script
        (word ([] : List UInt8).length) at_.cap s g ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨n, rows, row, itab, obj, method, out, call, extra, most, F', g, args, leaf, rich⟩ := t
  have c := h.taproot active size some_ F' enough w cache args.present
  obtain ⟨vm, pair, main, alt, q, s, ret, run⟩ := g.spends c args leaf rich selected coined ordered
    left right w.same
  exact ⟨vm, pair, main, alt, s, _, .inr ⟨_, _, _, _, _, _, _, rfl, ret.lookedUp⟩, run⟩

end BtcLean.Impl.ISA.X86.NewEngine
