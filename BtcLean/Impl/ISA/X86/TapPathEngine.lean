import BtcLean.Impl.ISA.X86.TapPathExecute
import BtcLean.Impl.ISA.X86.TapPathReturned
import BtcLean.Impl.ISA.X86.TapPathSupplies

/-!
  # btcd's NewEngine and Execute for a Taproot output on x86-64

  The caller passes the arguments of the spend to NewEngine and then calls
  Execute. The witness can be for the key path or for the script path, if
  verifyWitnessProgram decides the spend.

  Checked claims:
  * NewEngine returns an engine and a nil error, and Execute returns nil if and
    only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (versionOneScript witnessProgram_versionOne)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees taken taken_covers)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext scriptCheck verifyTaproot)

set_option maxRecDepth 65536

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word} {items : List Item}
  {wcap spare base F need tall price : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {V : Prop} {sc : Word}
  {C : (Word → Prop) → Memory → Word → Prop}

/-- For every spend of a Taproot output that verifyWitnessProgram decides, Execute agrees with the
full Script check on every engine that NewEngine returns. The premise `given` is about the verdict
of verifyWitnessProgram for this engine. The caller passes the signature cache `sc`, and
CheckSignature meets its contract for the caches that `C` allows. -/
theorem TapReturned.agreesBy {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State}
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s sc)
    (g : TapSupplies p lib H a fee I m tx.body base F need)
    (given : Decides p lib H vm wit tall items.length wcap base price V (taken vm pair J) s.mem)
    (rule : verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ (items.map Item.bytes).reverse
      key = .ok () ↔ V)
    (deep : 40 ≤ tall ∧ tall ≤ need + 248) (rich : tapBudget H base price ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have ret := h.rested
  have arrival := h.arrival
  have wide := h.wide
  have opened := h.opened (taken_covers wide)
  have same := ret.carry wide
  have verdict : TapGiven p lib H vm i (r 0 + 2) wit key items tall wcap base price V
      (taken vm pair J) s.mem :=
    ⟨opened.input, ⟨opened.names.2.1, opened.names.2.2.1, opened.names.1⟩, opened.size, given⟩
  have top : s.regs 4 = old + 208 := by
    rw [ret.top, h.top]
    bv_omega
  have ready := h.program_called (fee := F) (need := need + 248) (spare := spare)
    (grow := 0) (sign := 0)
    (extra := fun J heap => TapInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩
      (NewEngine.given [] (versionOneScript key) at_.script at_.cap r) J heap sc C)
    (steady := fun _ _ _ _ h same => h.steady same) (witnessProgram_versionOne opened.size) ret
    arrival wide (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) g.deep
    (by rw [key_length opened.size]; exact h.left)
    ⟨h.factsBy g.image ret arrival wide _ rfl rfl rfl held, g.between.steady same,
      g.code.steady same⟩
  have still := h.call_off (ra := ra) arrival top
  refine (execute_tap_accepts (base := base) (F := F) (need := need) (tall := tall)
    (prog := r 0 + 2) (wit := wit) (room := wcap)
    (S := NewEngine.given [] (versionOneScript key) at_.script at_.cap r)
    (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩)
    (w := opening a r vm pair J spare) g.runtime rfl rfl rfl ?_ g.more h.active.1
    h.active.2 ordered selected coined left.symm right.symm witness rfl rfl ⟨rfl, rfl⟩ h.area.2
    deep rich ?_ rule ready checks).mono fun t back => h.judged back.run back.verdict
  · exact g.price _ rfl rfl (fun J heap h => h.inputs.spend.body.symm) h.short.2 le_rfl le_rfl
  · exact verdict.kept (fun x mem => ⟨mem, still x (arrival.taking.off x mem)⟩) fun off one =>
      h.spares arrival top off 8 (by omega)

/-- For every spend of a Taproot output that verifyWitnessProgram decides, Execute agrees with the
full Script check on every engine that NewEngine returns. The premise `given` is about the verdict
of verifyWitnessProgram for this engine. The caller passes no signature cache. -/
theorem TapReturned.agrees {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word}
    {s : State}
    (h : TapReturned p live I J respond H a (34 * F + spare) m r f old fs ra wit items wcap key at_
      flags ⟨coins.map Coin.output, i, tx⟩ vm pair main alt x o s)
    (g : TapSupplies p lib H a fee I m tx.body base F need)
    (given : Decides p lib H vm wit tall items.length wcap base price V (taken vm pair J) s.mem)
    (rule : verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ (items.map Item.bytes).reverse
      key = .ok () ↔ V)
    (deep : 40 ≤ tall ∧ tall ≤ need + 248) (rich : tapBudget H base price ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.agreesBy g given rule deep rich selected coined ordered left right witness
    (C := fun _ _ x => x = 0) (fun _ _ _ => rfl) fun K heap _ => (g.runtime.signing K heap).checks

/-- For every spend of a Taproot output that verifyWitnessProgram decides, NewEngine returns an
engine, and Execute agrees with the full Script check. The premise `given` is about the verdict
of verifyWitnessProgram for the returned engine. -/
theorem TapCaller.spends
    (h : TapCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit items wcap key at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (g : TapSupplies p lib H a fee I m tx.body base F need)
    (given : ∀ vm pair main alt q s,
      ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
        (nativeWords r 1 key.length) n row obj method out q s →
      Decides p lib H vm wit tall items.length wcap base price V (taken vm pair (withCell r q I))
        s.mem)
    (rule : verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ (items.map Item.bytes).reverse
      key = .ok () ↔ V)
    (deep : 40 ≤ tall ∧ tall ≤ need + 248) (rich : tapBudget H base price ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = (items.map Item.bytes).reverse) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  exact ⟨vm, pair, main, alt, q, s, ret, (h.returned ret).agrees g (given vm pair main alt q s ret)
    rule deep rich selected coined ordered left right witness⟩

end BtcLean.Impl.ISA.X86.WitnessTap
