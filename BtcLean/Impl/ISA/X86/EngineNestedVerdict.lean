import BtcLean.Impl.ISA.X86.EngineNativeVerdict
import BtcLean.Impl.ISA.X86.EngineNestedCalled
import BtcLean.Impl.ISA.X86.EngineNestedText
import BtcLean.Impl.ISA.X86.LoopNestedRun

/-!
  # The verdict of btcd for P2WPKH and P2WSH inside P2SH on x86-64

  The caller calls NewEngine and then Execute. The input script is the canonical push of the
  redeem script, and NewEngine refuses every other input script for such a redeem script. The
  witness script can be any script. The witness can have any number of items, but the script starts
  with at most 1,000 items.

  Checked claims:
  * For every spend of a P2SH output with a redeem script that is a version-zero witness
    program, NewEngine returns an engine.
  * Execute on this engine returns a nil error if and only if the full Script check accepts
    the spend.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Fees ProgramInputs execute_nested_accepts headless nestedBudget
  program_headless programJob)
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra : Word}
  {i count room : Nat} {sig pk redeem program : List UInt8} {flags : Script.Flags}
  {lib : Library} {fee : Fees} {base F need spare c : Nat} {wit : Word} {items : List Item}
  {J : Word → Prop} {vm pair main alt cap : Word} {s : State} {o : Word × Word} {x : Word}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}

/-- For a spend of a P2SH output with a version-zero witness program as its redeem script, Execute
agrees with the full Script check on every engine that NewEngine returns. If the program starts a
script, then this script has at most 1,000 items on its stack. -/
theorem EngineBase.nested_runs
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : x ≠ 0 ∧ CachedHashes (Seen p J) s.mem x tx.body)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongSupplies p lib H fee.stack items.length c)
    (small : ∀ script stack, Starts program (sent items) script stack → stack.length ≤ 1000)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (0, program)) (active : flags.witness = true)
    (ret : Rested true I vm pair main alt r x m at_.script (word sig.length) at_.cap s
      (some (nestedWords at_.script cap 0 program.length)) o)
    (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (enough : 10000 * F + spare ≤ H.room s.mem) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have A := h.nested_at (spare := spare) (ra := ra)
    (j := (programJob p H flags ⟨coins.map Coin.output, i, tx⟩ ⟨vm, main, alt, pair, 2, 0, 0, 0, 0⟩
      (given sig pk at_.script at_.cap r) F (need + 248) 1).script
        (given sig pk at_.script at_.cap r) 0) w long small ret arrival wide only found ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ (program_headless (H := H) (flags := flags) (fee := F)
      (need := need + 248) (mark := 1))
  have ready := h.nested_called (fee := F) (need := need + 248) (spare := spare)
    (extra := fun J heap => ProgramInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0⟩ (given sig pk at_.script at_.cap r) (headless vm J) heap
        1) only found ret arrival wide
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) g.deep
    (by have := h.short.1; have := Nat.mul_le_mul_right F this; omega)
    (h.witness_facts g.image more w ret arrival wide ⟨vm, main, alt, pair, 2, 0, 0, 0, 0⟩ rfl rfl
      rfl fun _ => hashes)
    (steady := fun _ _ _ _ h same => h.thin same)
  refine (execute_nested_accepts (base := base) (F := F) (need := need) (c := c)
    (S := given sig pk at_.script at_.cap r) (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0⟩)
    (w := opening a r vm pair J spare) g.runtime more.calls more.wires more.sums rfl rfl ?_
    g.more copy ordered selected spent left.symm right.symm w.same only lock
    found (h.witness active).1 active ⟨rfl, rfl⟩ h.area.2 rich A ready).mono fun t done =>
      h.judged done.run done.verdict
  refine fun version pl' script _ at₁ small => g.price _ rfl rfl (fun J heap h => ?_) small le_rfl
    le_rfl
  have := h.whole.inputs.spend.body
  rw [← at₁] at this
  exact this.symm

/-- For every spend of a P2SH output with a version-zero witness program as its redeem script,
NewEngine returns an engine, and Execute agrees with the full Script check. If the program starts a
script, then this script has at most 1,000 items on its stack. -/
theorem EngineCaller.nested_spends
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (hashes : HashArguments p I m r ⟨coins.map Coin.output, i, tx⟩ 0)
    (code : PushCode p live m old) (deep : RedeemStack p live respond m r f old fs)
    (arguments : FetchArguments m r old)
    (answers : PushRuntime p live respond old fs r f m (at_.script + 1) redeem.length)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (long : 1000 < items.length → LongSupplies p lib H fee.stack items.length c)
    (small : ∀ script stack, Starts program (sent items) script stack → stack.length ≤ 1000)
    (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (0, program)) (active : flags.witness = true)
    (wide : 7 ≤ redeem.length ∨ Execute.Blocks p) :
    ∃ vm pair main alt s cap, Built true p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s (some (nestedWords at_.script cap 0 program.length)) ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have p2sh : flags.p2sh = true := (h.witness active).1
  obtain ⟨vm, pair, main, alt, s, cap, -, ret⟩ := h.returns_nested only lock found wide active deep
    code arguments answers
  have marked : (flags.p2sh && isPayToScriptHash pk) = true := by rw [p2sh, lock]; rfl
  obtain ⟨arrival, enough⟩ := h.later vm pair main alt s _ (marked.symm ▸ ret)
  have rested := h.rested ret.done
  exact ⟨vm, pair, main, alt, s, cap, ret, h.nested_runs g more w
    (hashes.after rested.same fun _ h => h) copy long small rich ordered selected spent left right
    only lock found active rested arrival (fun _ h => h) enough⟩

end BtcLean.Impl.ISA.X86.NewEngine
