import BtcLean.Impl.ISA.X86.TapPathEngine
import BtcLean.Impl.ISA.X86.TreePathGiven
import BtcLean.Impl.ISA.X86.TreePathSupplies

/-!
  # btcd's NewEngine and Execute for a script path of Taproot on x86-64

  The caller passes the arguments of the spend to NewEngine and then calls
  Execute. The rule of Script decides the spend before it runs the script: the
  control block or the commitment is wrong, the leaf version is unknown, or the
  tapscript has an OP_SUCCESS opcode or does not parse.

  Checked claims:
  * NewEngine returns an engine and a nil error, and Execute returns nil if and
    only if the consensus rule `scriptCheck` accepts the input. The witness can
    have an annex and any number of items for the script.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (earlyVerdict earlyVerdict_rule versionOneScript)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees taken_covers)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessTap (TapCaller TapReturned lenient_flags tapBudget taproot_flag)
open BtcLean.Script (scriptCheck)
open BtcLean.Script.Taproot (stripAnnex)

set_option maxRecDepth 65536

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap most spare base F need call extra : Nat} {key control script : List UInt8}
  {inputs : List (List UInt8)} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {ok : Bool} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- For every spend by a script path of Taproot that ends before its script runs, Execute agrees
with the full Script check on every engine that NewEngine returns. The caller passes the
signature cache `sc`, and CheckSignature meets its contract for the caches that `C` allows. -/
theorem TreeSupplies.agreesBy {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State} (g : TreeSupplies p lib H a fee I m tx.body base F need call extra most)
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s sc)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = some ok)
    (short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
      (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (rich : tapBudget H base (treeCost H call extra control) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have least := g.least
  have ⟨deep, cached⟩ := WitnessTap.TapSupplies.bounds (ctx := ⟨coins.map Coin.output, i, tx⟩)
    g.toTapSupplies flags
  have same := h.rested.carry h.wide
  have opened := h.opened (taken_covers h.wide)
  refine h.agreesBy (tall := need) (V := ok = true) g.toTapSupplies ?_
    (earlyVerdict_rule split early) (by omega) rich selected coined ordered left right witness held
      checks
  have given : TreeGiven p vm i (r 0 + 2) wit key control script inputs items wcap most
      (Loop.taken vm pair J) s.mem := {
    input := opened.input
    names := ⟨opened.names.2.1, opened.names.2.2.1, opened.names.1⟩
    large := by
      rw [opened.names.2.2.2, h.program]
      exact opened.large
    size := h.program
    fixed := opened.fixed
    flags := by
      rw [opened.flags]
      exact ⟨taproot_flag h.active.2, lenient_flags flags⟩
    marks := ⟨opened.spend.version, opened.spend.mark⟩
    split := split
    short := short }
  exact given.decides early (g.code.steady same) (g.build.steady same) (g.tree.steady same)
    (g.leaf.steady same) cached (by omega)

/-- For every spend by a script path of Taproot that ends before its script runs, Execute agrees
with the full Script check on every engine that NewEngine returns. -/
theorem TreeSupplies.agrees {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State} (g : TreeSupplies p lib H a fee I m tx.body base F need call extra most)
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = some ok)
    (short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
      (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (rich : tapBudget H base (treeCost H call extra control) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  g.agreesBy h split early short rich selected coined ordered left right witness
    (C := fun _ _ x => x = 0) (fun _ _ _ => rfl)
    fun K heap _ => (g.toTapSupplies.runtime.signing K heap).checks

/-- For every spend by a script path of Taproot that ends before its script runs, NewEngine
returns an engine, and Execute agrees with the full Script check. -/
theorem TreeSupplies.spends
    (g : TreeSupplies p lib H a fee I m tx.body base F need call extra most)
    (h : TapCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit items wcap key at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = some ok)
    (short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
      (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (rich : tapBudget H base (treeCost H call extra control) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  exact ⟨vm, pair, main, alt, q, s, ret, g.agrees (h.returned ret) split early short rich selected
    coined ordered left right witness⟩

end BtcLean.Impl.ISA.X86.WitnessTree
