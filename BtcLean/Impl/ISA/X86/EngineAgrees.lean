import BtcLean.Impl.ISA.X86.EngineDecides
import BtcLean.Impl.ISA.X86.EngineFetcher
import BtcLean.Impl.ISA.X86.EngineLateVerdict
import BtcLean.Impl.ISA.X86.EngineLaterVerdict
import BtcLean.Impl.ISA.X86.EngineNativeVerdict
import BtcLean.Impl.ISA.X86.EngineNestedVerdict
import BtcLean.Impl.ISA.X86.EngineProgramGiven
import BtcLean.Impl.ISA.X86.EngineRefusesEmpty
import BtcLean.Impl.ISA.X86.EngineRefusesScripts
import BtcLean.Impl.ISA.X86.EngineRefusesSpends
import BtcLean.Impl.ISA.X86.EngineServices
import BtcLean.Impl.ISA.X86.EngineTaproot

/-!
  # btcd agrees with the Script check on x86-64

  This module joins the results for all kinds of spends. A caller of btcd calls NewEngine. If it
  gets an engine and no error, then it calls Execute.

  Checked claims:
  * For every spend, NewEngine either refuses the spend, or it returns an engine and Execute
    returns the verdict. In both cases btcd accepts the spend if and only if the full Script
    check does.
  * The two scripts can be any scripts, and a witness program can have any version. The witness can
    have any number of items, and a spend can run a tapscript. The theorem has no condition on the
    spend besides what the runtime must provide for it.
  * The caller can pass the hashes of the transaction, or it can pass nil. btcd's block validation
    passes nil for a transaction without witness data. If an input of such a transaction spends a
    witness program, then NewEngine computes the hashes. This includes Taproot spends. They have
    one more condition, which every transaction meets that is no coinbase transaction: the
    outpoint of the signed input is not the null outpoint.
  * The caller can pass a signature cache. `agreesBy` holds for every cache that the ECDSA and the
    BIP340 checks allow, and `agrees` is its case without a cache.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (Blocks invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees)
open BtcLean.Script
open BtcLean.Serialize

/-- What the caller of btcd sees. Either NewEngine returns an engine and Execute returns the
verdict, or NewEngine returns an error. If the caller passes a fetcher, then NewEngine may have
asked it for the spent output. If the caller passes no hashes, then NewEngine may have computed
them. -/
def Agrees (p : Permissions) (lib : Library) (live protect I : Word → Prop)
    (respond : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (old fs ra script cap : Word) (sig : List UInt8) (verdict : Bool) : Prop :=
  (∃ hash vm pair main alt s g, Created hash p live respond old fs vm pair main alt r f m script
      (word sig.length) cap s g ∧ Served p lib (Judged old ra verdict) (invoke s ra)) ∨
    (∃ k, Refuses k p live respond old fs r f m verdict) ∨
      RejectedPush p live respond old fs m r f script cap sig verdict ∨
        RejectedEmpty p live respond old fs m r f verdict ∨
          RejectedScript p live protect respond old fs r f m verdict ∨
            JudgedLate p lib live I respond m r f old fs ra script (word sig.length) cap verdict

/-- Where the engine gets the hashes of the transaction for a witness program of the version `ver`.
The caller passes them, and it passes nil or a fetcher. Or the caller passes nil for the hashes and
a fetcher that knows all spent outputs. NewEngine then computes the hashes. -/
def Hashing (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (room : Nat) (m : Memory)
    (r : Nat → Word) (f : Flags) (old fs : Word) (hash : Bool) (script len cap : Word)
    (ctx : SpendContext) (ver : Nat) : Prop :=
  (HashArguments p I m r ctx ver ∧
      Fetching p live I respond H a room m r f old fs hash script len cap) ∨
    ∃ e cost most dear bulk method answer,
      HashesLate p lib live I respond H a room m r f old fs ctx.spentOutputs e cost most dear bulk
        method answer

/-- What a spend of the Taproot output with the key `key` needs besides. A caller that passes the
hashes also passes a fetcher. If NewEngine computes the hashes, then only a spend with a witness
needs more. -/
def TaprootGiven (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (fee : Fees) (room : Nat)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap : Word) (ctx : SpendContext)
    (items : List Item) (key : List UInt8) (base F need spare : Nat) : Prop :=
  (r 10 ≠ 0 → TaprootSpend p lib live I respond H a fee room m r f old fs script cap ctx items key
      base F need spare) ∧
    (r 10 = 0 → items ≠ [] → TaprootLate p lib H a fee I m ctx items key base F need spare)

/-- What a Taproot output needs with the signature cache `sc`: the facts of `TaprootGiven`, and
the BIP340 check allows the cache. -/
def TaprootGivenWith (p : Permissions) (lib : Library) (live I : Word → Prop)
    (respond : State → Option State) (H : GoHeap) (a : StackArea) (fee : Fees) (room : Nat)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap : Word) (ctx : SpendContext)
    (items : List Item) (key : List UInt8) (base F need spare : Nat) (sc : Word) : Prop :=
  (r 10 ≠ 0 → TaprootSpendWith p lib live I respond H a fee room m r f old fs script cap ctx items
      key base F need spare sc) ∧
    (r 10 = 0 → items ≠ [] → TaprootLateWith p lib H a fee I m ctx items key base F need spare sc)

variable {p : Permissions} {live protect I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra wit : Word}
  {i room : Nat} {sig pk : List UInt8} {flags : Script.Flags} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {lib : Library} {fee : Fees} {base F need spare c : Nat}
  {items : List Item} {sc : Word} {C : (Word → Prop) → Memory → Word → Prop}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
    sig.length}

/-- For two good scripts, btcd accepts a spend if and only if the full Script check does. The
caller passes nil or a fetcher for spent outputs. For a Taproot output it passes a fetcher. If the
caller passes no hashes, then it also passes a fetcher for every witness program. The caller
passes the signature cache `sc`. `C` allows it for all inputs and memories that keep the inputs
`I` and their bytes, and CheckSignature meets its contract for the caches that `C` allows. For
Taproot the BIP340 check allows the cache. -/
theorem EngineCaller.agreesBy
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (errors : ScriptErrors p live protect respond m r f old fs at_.script at_.cap sig)
    (services : SpendServices p live respond m r f old fs pk)
    (w : flags.witness = true →
      WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : flags.witness = true → ∀ ver, Finds sig pk ver →
      Hashing p lib live I respond H a (10000 * F + spare) m r f old fs
        (flags.p2sh && isPayToScriptHash pk) at_.script (word sig.length) at_.cap
        ⟨coins.map Coin.output, i, tx⟩ ver)
    (tap : ∀ key, flags.witness = true ∧ flags.taproot = true → sig = [] → key.length = 32 →
      pk = Spend.versionOneScript key →
        TaprootGivenWith p lib live I respond H a fee (10000 * F + spare) m r f old fs at_.script
          at_.cap ⟨coins.map Coin.output, i, tx⟩ items key base F need spare sc)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : Loop.nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (held : ∀ K heap, (∀ x, I x → K x ∧ heap x = m x) → C K heap sc)
    (checks : ∀ K heap, C K heap sc → Ecdsa.Needs p lib H fee.stack fee.check K heap →
      SigCache.Checks p lib H (120 + fee.stack) fee.check K heap (C K heap)) :
    Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
      (scriptCheck flags coins i tx) := by
  have enough : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ spare ∧
      10000 * F + 3 * H.charge 24 ≤ spare ∧
      10000 * F + 4 * H.charge 24 + WitnessStart.startCost H (2 * F) c ≤ spare := by
    unfold Loop.nestedBudget at rich
    omega
  -- two empty scripts
  by_cases blank : sig = [] ∧ pk = []
  · obtain ⟨rfl, rfl⟩ := blank
    exact .inr (.inr (.inr (.inl (h.refuses_empty errors.box errors.table services.nothing ordered
      selected spent left right))))
  have some' : sig ≠ [] ∨ pk ≠ [] := not_and_or.mp blank
  -- an input script that is not push-only
  by_cases wrong : flags.p2sh = true ∧ isPayToScriptHash pk = true ∧ isPushOnly sig = false
  · exact .inr (.inr (.inl (h.refuses errors.scanner errors.scanning ordered selected spent left
      right wrong.2.2 wrong.2.1 wrong.1)))
  have push (both : flags.p2sh = true) (lock : isPayToScriptHash pk = true) :
      isPushOnly sig = true := by
    by_contra other
    exact wrong ⟨both, lock, Bool.eq_false_iff.mpr other⟩
  -- a spend without a witness and without a witness program
  have plain (free : flags.witness = true → tx.inputWitness i = [] ∧ witnessProgram? pk = none ∧
      (isPayToScriptHash pk = true → witnessProgram? (FinalData.last sig).data = none)) :
      Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
        (scriptCheck flags coins i tx) := by
    by_cases redeem : flags.p2sh = true ∧ isPayToScriptHash pk = true
    · obtain ⟨vm, pair, main, alt, s, ret, run⟩ := h.redeemsBy g more.calls.scripts more.image copy
        enough.1 ordered selected spent left right (push redeem.1 redeem.2) redeem.2 redeem.1
        (fun on => ⟨(free on).1, (free on).2.2 redeem.2, services.deep⟩) held checks
      exact .inl ⟨_, vm, pair, main, alt, s, _, .inl ret, run⟩
    have bare : Loop.Bare flags pk (tx.inputWitness i) := by
      refine ⟨?_, ?_⟩
      · by_contra both
        simp only [not_or, Bool.not_eq_false] at both
        exact redeem both
      · by_contra both
        simp only [not_or, Bool.not_eq_false] at both
        exact both.2 ⟨(free both.1).2.1, (free both.1).1⟩
    obtain ⟨vm, pair, main, alt, s, ret, run⟩ := h.spendsBy g enough.2.1 ordered selected spent
      left right some' bare held checks
    exact .inl ⟨_, vm, pair, main, alt, s, _, .inl ret, run⟩
  by_cases on : flags.witness = true
  swap
  · exact plain fun yes => absurd yes on
  obtain ⟨both, -, -⟩ := h.witness on
  cases reason : refusal sig pk (tx.inputWitness i) with
  | some k =>
    -- the witness rule refuses the spend
    refine .inr (.inl ⟨k, h.refuses_witness reason on some' (fun lock => ⟨push both lock,
      services.deep⟩) services.helpers services.box (fun is => ⟨services.code, fun j _ _ =>
        services.answers _ _ ?_⟩) ordered selected spent left right⟩)
    subst is
    have found : (witnessProgram? (FinalData.last sig).data).isSome := by
      unfold refusal at reason
      split at reason
      · split at reason <;> cases reason
      split at reason
      · next found => exact found.2
      · split at reason <;> cases reason
    obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
    exact (nested_shape found).1.2.trans (by decide)
  | none =>
    unfold refusal at reason
    split at reason
    · -- a native witness program
      next found =>
      split at reason
      swap
      · cases reason
      next nil =>
      obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
      subst nil
      have args := w on
      have present := services.present fun none => by rw [none] at found; cases found
      rcases hashes on ver (.inl ⟨rfl, program, found⟩) with
        ⟨cached, fetch⟩ | ⟨e, cost, most, dear, bulk, method, answer, late⟩
      swap
      · exact .inr (.inr (.inr (.inr (.inr (h.native_lateBy late (fun rule key size is =>
          (tap key ⟨on, rule⟩ rfl size is).2 late.nil) g more args copy long rich ordered selected
          spent left right found on present held checks)))))
      by_cases taproot : flags.taproot = true ∧ ver = 1 ∧ program.length = 32
      · obtain ⟨rule, rfl, size⟩ := taproot
        obtain rfl := versionOne_shape found size
        obtain ⟨vm, pair, main, alt, s, w', ret, run⟩ := h.toEngineBase.taproot_spendsBy
          ⟨on, rule⟩ size present cached.present
          ((tap program ⟨on, rule⟩ rfl size rfl).1 cached.present) (by omega) args selected spent
          ordered left right held checks
        exact .inl ⟨_, vm, pair, main, alt, s, _, ret, run⟩
      rw [program_ordinary found, Bool.and_false] at fetch
      obtain ⟨vm, pair, main, alt, s, J, o, ret, built, arrival, wide, left'⟩ :=
        h.opens_program found on present cached.present fetch
      refine .inl ⟨_, vm, pair, main, alt, s, _, ret, ?_⟩
      have rested := h.rested built
      by_cases zero : ver = 0
      · subst zero
        exact h.native_runs g more args (cached.after rested.same wide) copy long enough.2.2
          ordered selected spent left right found on rested arrival wide left' held checks
      exact h.later_runs g more args (by omega) ordered selected spent left right found on zero
        taproot rested arrival wide left' held checks
    next none' =>
    rw [Option.not_isSome_iff_eq_none] at none'
    split at reason
    · -- a witness program inside P2SH
      next found =>
      split at reason
      swap
      · cases reason
      next only =>
      obtain ⟨lock, found⟩ := found
      obtain ⟨⟨ver, program⟩, found⟩ := Option.isSome_iff_exists.mp found
      have args := w on
      rcases hashes on ver (.inr ⟨lock, _, program, only, found⟩) with
        ⟨cached, fetch⟩ | ⟨e, cost, most, dear, bulk, method, answer, late⟩
      swap
      · exact .inr (.inr (.inr (.inr (.inr (h.wrapped_lateBy late g more services args copy long
          rich ordered selected spent left right only lock found on held checks)))))
      rw [both, lock] at fetch
      obtain ⟨vm, pair, main, alt, s, J, o, c', ret, built, arrival, wide, left'⟩ :=
        h.opens_nested only lock found (.inr services.blocks) on services.deep services.code
          (services.answers _ _ ((nested_shape found).1.2.trans (by decide))) cached.present fetch
      refine .inl ⟨_, vm, pair, main, alt, s, _, ret, ?_⟩
      have rested := h.rested built
      by_cases zero : ver = 0
      · subst zero
        exact h.nested_runs g more args (cached.after rested.same wide) copy long rich
          ordered selected spent left right only lock found on rested arrival wide left' held checks
      exact h.later_nested_runs g more args copy rich ordered selected spent left right only lock
        found on zero rested arrival wide left' held checks
    next other =>
    split at reason
    swap
    · cases reason
    next empty =>
    refine plain fun _ => ⟨empty, none', fun lock => ?_⟩
    exact Option.not_isSome_iff_eq_none.mp fun found => other ⟨lock, found⟩

/-- For two good scripts, btcd accepts a spend if and only if the full Script check does. The
caller passes nil or a fetcher for spent outputs. For a Taproot output it passes a fetcher. If the
caller passes no hashes, then it also passes a fetcher for every witness program. -/
theorem EngineCaller.agrees
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (errors : ScriptErrors p live protect respond m r f old fs at_.script at_.cap sig)
    (services : SpendServices p live respond m r f old fs pk)
    (w : flags.witness = true →
      WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : flags.witness = true → ∀ ver, Finds sig pk ver →
      Hashing p lib live I respond H a (10000 * F + spare) m r f old fs
        (flags.p2sh && isPayToScriptHash pk) at_.script (word sig.length) at_.cap
        ⟨coins.map Coin.output, i, tx⟩ ver)
    (tap : ∀ key, flags.witness = true ∧ flags.taproot = true → sig = [] → key.length = 32 →
      pk = Spend.versionOneScript key →
        TaprootGiven p lib live I respond H a fee (10000 * F + spare) m r f old fs at_.script
          at_.cap ⟨coins.map Coin.output, i, tx⟩ items key base F need spare)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : Loop.nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk) :
    Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
      (scriptCheck flags coins i tx) :=
  h.agreesBy g more errors services w hashes
    (fun key on nil size eq => ⟨fun c => ((tap key on nil size eq).1 c).nil,
      fun z ne => ((tap key on nil size eq).2 z ne).nil⟩) copy long rich ordered selected spent
    left right (C := fun _ _ x => x = 0) (fun _ _ _ => rfl)
    fun K heap _ => (g.runtime.signing K heap).checks

/-- btcd accepts a spend if and only if the full Script check does. The two scripts can be any
scripts, and a witness program can have any version. The caller gives the facts about Execute and
about the witness only for good scripts, because btcd looks at nothing else in the other cases. -/
theorem ScriptCaller.agrees
    (e : ScriptCaller p live respond m r f old fs (pk := pk) at_ flags)
    (errors : ScriptErrors p live protect respond m r f old fs at_.script at_.cap sig)
    (h : Good sig → Good pk →
      EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
        ⟨coins.map Coin.output, i, tx⟩ ∧ SpendServices p live respond m r f old fs pk ∧
      (flags.witness = true →
        WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room) ∧
      (flags.witness = true → ∀ ver, Finds sig pk ver →
        Hashing p lib live I respond H a (10000 * F + spare) m r f old fs
          (flags.p2sh && isPayToScriptHash pk) at_.script (word sig.length) at_.cap
          ⟨coins.map Coin.output, i, tx⟩ ver) ∧
      ∀ key, flags.witness = true ∧ flags.taproot = true → sig = [] → key.length = 32 →
        pk = Spend.versionOneScript key →
          TaprootGiven p lib live I respond H a fee (10000 * F + spare) m r f old fs at_.script
            at_.cap ⟨coins.map Coin.output, i, tx⟩ items key base F need spare)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongWitness p lib H fee.stack items.length c)
    (rich : Loop.nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk) :
    Agrees p lib live protect I respond m r f old fs ra at_.script at_.cap sig
      (scriptCheck flags coins i tx) := by
  by_cases good : Good sig ∧ Good pk
  · obtain ⟨caller, services, w, hashes, tap⟩ := h good.1 good.2
    exact caller.agrees g more errors services w hashes tap copy long rich ordered selected
      spent left right
  subst left right
  rcases e.refuses errors ordered selected spent good with refused | refused
  · exact .inr (.inr (.inl refused))
  · exact .inr (.inr (.inr (.inr (.inl refused))))

end BtcLean.Impl.ISA.X86.NewEngine
