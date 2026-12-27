import BtcLean.Impl.ISA.X86.EngineLongSupplies
import BtcLean.Impl.ISA.X86.EngineProgramGiven
import BtcLean.Impl.ISA.X86.LeafEngineSupplies
import BtcLean.Impl.ISA.X86.LeafExecute
import BtcLean.Impl.ISA.X86.SignReturned
import BtcLean.Impl.ISA.X86.TreePathEngine

/-!
  # btcd's NewEngine and Execute for a spend by a tapscript on x86-64

  The caller passes the arguments of the spend to NewEngine and then calls Execute. Execute runs
  the output script, checks the commitment of the script path and runs the tapscript.

  Checked claims:
  * NewEngine returns an engine and a nil error, and Execute returns nil if and only if the
    consensus rule `scriptCheck` accepts the input.
  * This holds with every signature cache that the ECDSA and the BIP340 checks allow.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (earlyVerdict versionOneScript witnessProgram_versionOne)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessTap (SignCaller SignInputs TapInputs TapReturned lenient_flags
  taproot_flag)
open BtcLean.Script
open BtcLean.Script.Taproot (annex? stripAnnex)

set_option maxRecDepth 65536

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap most spare base F need call extra : Nat} {key control script : List UInt8}
  {inputs : List (List UInt8)} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {R : Rates} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- The heap for a tapscript of `size` bytes with `count` items and the budget `weight`, for the
steps around it, and for the check of its commitment. -/
def engineBudget (H : GoHeap) (R : Rates) (call extra : Nat) (control : List UInt8)
    (count size weight : Nat) : Nat :=
  size * R.fee + R.reserve size weight + R.fee + 4 * H.charge 24 +
    tapCost H call extra control count

/-- A script that runs has complete pushes. -/
private theorem early_parses (early : earlyVerdict key control script = none) :
    Spend.Parses script := by
  by_contra bad
  unfold earlyVerdict at early
  split at early
  · split at early
    · split at early
      · cases early
      · cases early
      · next done =>
        rw [Spend.scan_malformed (by simp [Scan.found, done]) bad] at done
        cases done
    · cases early
  · cases early

/-- For every spend by a tapscript, Execute agrees with the full Script check on every engine that
NewEngine returns. The caller passes the signature cache `sc`, the BIP340 check allows it, and
the ECDSA check meets its contract for the caches that `C` allows. -/
theorem LeafSupplies.agreesBy {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State}
    (g : LeafSupplies p lib H a fee I m tx.body base F need call extra most R
      (annex? (items.map Item.bytes).reverse) script)
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s sc)
    (sign : SignInputs p J s.mem ⟨coins.map Coin.output, i, tx⟩ x o most)
    (long : ∀ y, annex? (items.map Item.bytes).reverse = some y →
      (Script.Sighash.serializeScriptCode y).length ≤ most)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none)
    (short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
      (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (weight : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31)
    (rich : engineBudget H R call extra control inputs.length script.length
      (witnessSerializedSize (items.map Item.bytes).reverse + 50) ≤ spare)
    (crowd : 1000 < inputs.length → ∃ copy,
      LongSupplies p lib H fee.stack (inputs.length + 1) copy ∧
        engineBudget H R call extra control inputs.length script.length
          (witnessSerializedSize (items.map Item.bytes).reverse + 50) + copy ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse)
    (cache : SigCache.TapCache p lib H (fee.stack + 128) most call I m sc)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have done := h.rested
  have arrival := h.arrival
  have wide := h.wide
  have cover := headless_covers arrival done.separate fun _ => id
  have thin : ∀ x, headless vm (taken vm pair J) x → taken vm pair J x ∧ s.mem x = s.mem x :=
    fun _ mem => ⟨mem.1, rfl⟩
  have above : Covers vm pair I (headless vm (taken vm pair J)) :=
    { cover with old := fun x mem => cover.old x (wide x mem) }
  have same : ∀ x, I x → headless vm (taken vm pair J) x ∧ s.mem x = m x :=
    fun x mem => ⟨above.old x mem, done.same x mem⟩
  have opened := h.opened above
  have base_ := (sign.kept fun x mem => ⟨cover.old x mem, rfl⟩).base done opened long g.items
  have given : TreeGiven p vm i (r 0 + 2) wit key control script inputs items wcap most
      (headless vm (taken vm pair J)) s.mem := {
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
  have top : s.regs 4 = old + 208 := by
    rw [done.top, h.top]
    bv_omega
  let pl : Place := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩
  let S : Scripts := NewEngine.given [] (versionOneScript key) at_.script at_.cap r
  let ctx : SpendContext := ⟨coins.map Coin.output, i, tx⟩
  let annex := annex? (items.map Item.bytes).reverse
  have facts : LeafInputs p lib H fee.stack call extra most ctx annex pl S
      (headless vm (taken vm pair J)) s.mem sc C := {
    inputs := h.facts_inBy g.image done arrival above _ rfl rfl rfl held
    image := g.between.steady same
    code := g.code.steady same
    tools := ⟨g.tools.build.steady same, fun t mem => (g.tools.texts t mem).steady same⟩
    tree := g.tree.steady same
    leaf := g.leaf.steady same
    add := g.add.steady same
    base := base_
    schnorr := cache.now (fun x mem => (same x mem).1) fun x mem => (same x mem).2 }
  have ready := h.program_called (fee := F) (need := need + 248) (spare := spare)
    (grow := R.grow) (sign := R.sign)
    (extra := fun J heap => LeafInputs p lib H fee.stack call extra most ctx annex pl S
      (headless vm J) heap sc C)
    (steady := (leafRun p lib H fee.stack call extra most flags ctx annex pl S F
      (need + 248) R.grow R.sign sc C).steady) (witnessProgram_versionOne h.program) done
    arrival wide (SpendContext.signatureChecker ctx none none) g.deep
    (by rw [key_length h.program]; exact h.left) facts
  have still := h.call_off (ra := ra) arrival top
  have spend : LeafSpend (((leafRun p lib H fee.stack call extra most flags ctx annex pl S F
      (need + 248) R.grow R.sign sc C).script S 1).pay R.fee) lib (opening a r vm pair J spare) ctx
      i (r 0 + 2) wit key control script inputs items wcap call most extra fee.stack
      (invoke s ra).mem := {
    tree := (given.kept thin fun _ _ => rfl).kept
      (fun x mem => ⟨mem, still x (arrival.taking.off x mem)⟩) fun off one =>
        h.spares arrival top off 8 (by omega)
    base := fun _ _ h => h.whole.base
    early := early
    parsed := early_parses early
    weight := weight
    space := h.list_full done arrival rfl ⟨rfl, rfl, rfl⟩
    rich := rich
    crowd := fun many => by
      obtain ⟨copy, ⟨grows, rate, price, copies⟩, enough⟩ := crowd many
      exact {
        extra := leaf_headless (flags := flags) (fee := F) (need := need + 248) (grow := R.grow)
          (sign := R.sign)
        guard := guard_headless arrival
        records := ⟨arrival.list.read.1, fun j lt => ⟨arrival.list.read.2 j lt,
          cover.list _ (hits_offset (a := pair) (n := 48) lt)⟩⟩
        tree := given.kept (fun x mem => ⟨mem, still x (arrival.taking.off x mem.1)⟩) fun off one =>
          h.spares arrival top off 8 (by omega)
        grows := grows
        price := ⟨rate, price, by
          unfold engineBudget at enough
          rw [Nat.add_sub_cancel] at copies
          change R.fee + 4 * H.charge 24 + tapCost H call extra control inputs.length +
            3 * inputs.length * rate ≤ spare
          omega⟩ } }
  have run := execute_leaf_spend (base := base) (F := F) (need := need) (link := ra) (pl := pl)
    (S := S) (ctx := ctx) (items := items) (flags := flags) (call := call) g.runtime g.grows
    g.zero rfl rfl rfl
    (fun obj new text size => g.leafPrice _ rfl rfl (fun J heap h => h.1.inputs.spend.body.symm) rfl
      rfl le_rfl le_rfl rfl)
    (g.price _ rfl rfl (fun J heap h => h.inputs.spend.body.symm) h.short.2 le_rfl le_rfl)
    g.check g.more g.cheap g.wide h.active rfl rfl ⟨rfl, rfl⟩ h.area.2 spend ready checks
  have same := check_iff_verify (flags := flags) ordered selected coined
  rw [left, right, witness] at same
  refine run.mono fun t back => h.judged back.run ?_
  exact back.verdict.trans same.symm

/-- For every spend by a tapscript, Execute agrees with the full Script check on every engine that
NewEngine returns. -/
theorem LeafSupplies.agrees {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State}
    (g : LeafSupplies p lib H a fee I m tx.body base F need call extra most R
      (annex? (items.map Item.bytes).reverse) script)
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s)
    (sign : SignInputs p J s.mem ⟨coins.map Coin.output, i, tx⟩ x o most)
    (long : ∀ y, annex? (items.map Item.bytes).reverse = some y →
      (Script.Sighash.serializeScriptCode y).length ≤ most)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none)
    (short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
      (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (weight : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31)
    (rich : engineBudget H R call extra control inputs.length script.length
      (witnessSerializedSize (items.map Item.bytes).reverse + 50) ≤ spare)
    (crowd : 1000 < inputs.length → ∃ copy,
      LongSupplies p lib H fee.stack (inputs.length + 1) copy ∧
        engineBudget H R call extra control inputs.length script.length
          (witnessSerializedSize (items.map Item.bytes).reverse + 50) + copy ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  g.agreesBy h sign long split early short weight rich crowd selected coined ordered left right
    witness (SigCache.TapCache.none g.tools.build.verify.schnorr rfl) (C := fun _ _ x => x = 0)
    (fun _ _ _ => rfl) fun K heap _ => (g.runtime.signing K heap).checks

/-- For every spend by a tapscript, NewEngine returns an engine, and Execute agrees with the full
Script check. -/
theorem LeafSupplies.spends
    (g : LeafSupplies p lib H a fee I m tx.body base F need call extra most R
      (annex? (items.map Item.bytes).reverse) script)
    (h : SignCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit items wcap most key at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (split : (stripAnnex (items.map Item.bytes).reverse).reverse = control :: script :: inputs)
    (early : earlyVerdict key control script = none)
    (short : script.length < 2 ^ 31 ∧ 64 ≤ most ∧
      (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (weight : witnessSerializedSize (items.map Item.bytes).reverse + 50 < 2 ^ 31)
    (rich : engineBudget H R call extra control inputs.length script.length
      (witnessSerializedSize (items.map Item.bytes).reverse + 50) ≤ spare)
    (crowd : 1000 < inputs.length → ∃ copy,
      LongSupplies p lib H fee.stack (inputs.length + 1) copy ∧
        engineBudget H R call extra control inputs.length script.length
          (witnessSerializedSize (items.map Item.bytes).reverse + 50) + copy ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  exact ⟨vm, pair, main, alt, q, s, ret, g.agrees (h.returned ret) (h.signs ret) h.annex split early
    short weight rich crowd selected coined ordered left right witness⟩

end BtcLean.Impl.ISA.X86.WitnessTree
