import BtcLean.Impl.ISA.X86.EngineNestedVerdict
import BtcLean.Impl.ISA.X86.LoopLaterNested

/-!
  # Later witness versions in btcd on x86-64

  A witness program with an unknown version starts no script. The rule accepts
  the spend if the output script leaves a true item. The same is so for version
  one if the program does not have 32 bytes, if the rule for Taproot is not
  active, or if the program is inside P2SH.

  Checked claims:
  * On every engine that NewEngine returns for such a program, Execute agrees with
    the full Script check.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script
open BtcLean.Serialize

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra vm pair main alt prog cap wit : Word} {i count room ver : Nat}
  {sig pk redeem program : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {lib : Library}
  {fee : Fees} {base F need spare c : Nat} {items : List Multisig.Item} {coins : List Coin}
  {tx : Tx} {input : TxIn} {coin : Coin} {hash : Bool} {s : State} {o : Word × Word}

/-- The program follows two opcodes in the output script. -/
theorem EngineBase.native_text
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
    (found : witnessProgram? pk = some (ver, program)) :
    (Span (Seen p I) (r 0 + 2) program.length ∧
      ∀ j (lt : j < program.length), m (r 0 + 2 + word j) = program[j].toBitVec) ∧
      r 0 + 2 ≠ 0 ∧ program.length < 2 ^ 63 := by
  obtain ⟨op, shape, low, high⟩ := version_shape found
  have fits := h.scripts.2.1
  refine ⟨?_, fun zero => ?_, by omega⟩
  · have whole : Span (Seen p I) (r 0) pk.length := ⟨fits, fun j lt =>
      ⟨((h.locking.access.lookup j lt).2.2.1.2 j lt).2, h.scripts.2.2 j lt⟩⟩
    exact tail_text (front := [op, UInt8.ofNat program.length]) shape whole h.locking.contents
  · have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add] at this
    change ((r 0).toNat + 2) % 2 ^ 64 = 0 at this
    have size : pk.length = program.length + 2 := congrArg List.length shape
    omega

/-- When Execute starts, the engine holds the program with its version and the witness, and the
list of scripts is full. -/
theorem EngineBase.later_at
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags ctx)
    (w : WitnessArguments p I m r ctx wit items room)
    (ret : BuiltWith hash p live old fs vm pair main alt r m at_.script (word sig.length)
      at_.cap s (some ⟨word ver, prog, word program.length, cap⟩) o)
    (arrival : Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (text : Span (Seen p I) prog program.length)
    (read : ∀ j (lt : j < program.length), m (prog + word j) = program[j].toBitVec)
    (some' : prog ≠ 0 ∧ program.length < 2 ^ 63) :
    LaterInput p vm ctx.index prog program ver wit items.length room (taken vm pair J)
      (invoke s ra).mem ∧ readLE (invoke s ra).mem (vm + 144) 8 = 2 := by
  have top : s.regs 4 = old + 208 := by
    rw [ret.top, h.top]
    bv_omega
  have still : ∀ x, taken vm pair J x → (invoke s ra).mem x = s.mem x := fun x mem =>
    h.call_off arrival top x (arrival.taking.off x mem)
  have word' (off : Nat) (fits : off + 8 ≤ 440) :
      readLE (invoke s ra).mem (vm + word off) 8 = readLE s.mem (vm + word off) 8 :=
    Spend.TxRead.Spans.keep (P := a.Off) (h.call_off arrival top)
      (arrival.engine.off.field off 8 fits)
  obtain ⟨version, ptr, len, -⟩ := ret.words
  have full := (h.witness_input_in w ret arrival (taken_covers wide) text read some').steady
    fun x mem => ⟨mem, still x mem⟩
  exact ⟨⟨⟨full.tx, full.lined, full.index, full.slice⟩, ⟨(word' 392 (by decide)).trans ptr,
    (word' 400 (by decide)).trans len, (word' 384 (by decide)).trans version⟩, some'.1,
    text.mono fun _ seen => ⟨seen.1, .inl (wide _ seen.2)⟩⟩, (word' 144 (by decide)).trans
      ((congrArg (readLE s.mem · 8) (BitVec.add_assoc vm 128 16)).symm.trans ret.headers.1.2.2)⟩

/-- For every spend of an output with a witness program that starts no script and an empty input
script, Execute agrees with the full Script check. -/
theorem EngineBase.later_runs
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (rich : 10000 * F + 4 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = pk)
    (found : witnessProgram? pk = some (ver, program)) (active : flags.witness = true)
    (later : ver ≠ 0) (other : ¬(flags.taproot = true ∧ ver = 1 ∧ program.length = 32))
    (ret : BuiltWith false p live old fs vm pair main alt r m at_.script
      (word ([] : List UInt8).length) at_.cap s (some (nativeWords r ver program.length)) o)
    (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (enough : 10000 * F + spare ≤ H.room s.mem) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨⟨text, read⟩, some'⟩ := h.native_text found
  have ready := h.program_called (fee := F) (need := need + 248) (spare := spare)
    (extra := fun J heap => ProgramInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ (given [] pk at_.script at_.cap r) (headless vm J)
        heap 0 False)
    found ret arrival wide (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none)
    g.deep
    (by have := h.short.2; have := Nat.mul_le_mul_right F this; omega)
    (h.witness_facts g.image more w False.elim ret arrival wide
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ rfl rfl rfl)
    (steady := fun _ _ _ _ h same => h.thin same)
  have starts : Unstarted flags ver program false := ⟨later, fun one size _ =>
    Bool.eq_false_iff.mpr fun on => other ⟨on, one, size⟩⟩
  refine (execute_later_accepts (base := base) (F := F) (need := need)
    (S := given [] pk at_.script at_.cap r) (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩)
    (w := opening a r vm pair J spare) g.runtime more.calls more.wires more.sums rfl rfl rfl ?_
    g.more ordered selected spent left.symm right.symm rfl found starts active ⟨rfl, rfl⟩
    h.area.2 (by have := g.more 24 (by decide); unfold laterBudget; dsimp only [opening]; omega)
    (h.later_at w ret arrival wide text read some').1 ready).mono fun t done =>
      h.judged done.run done.verdict
  refine fun version pl' script _ at₁ small => g.price _ rfl rfl (fun J heap h => ?_) small le_rfl
    le_rfl
  have := h.whole.inputs.spend.body
  rw [← at₁] at this
  exact this.symm

/-- For every spend of a P2SH output with a witness program of a later version as its redeem
script, Execute agrees with the full Script check. -/
theorem EngineBase.later_nested_runs
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sig.length}
    (h : EngineBase p live I respond a m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩)
    (g : Supplies p lib H a fee I m tx.body base F need) (more : WitnessSupplies p lib H fee I m)
    (w : WitnessArguments p I m r ⟨coins.map Coin.output, i, tx⟩ wit items room)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c) (rich : nestedBudget H F c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (only : sig = pushEncoding redeem) (lock : isPayToScriptHash pk = true)
    (found : witnessProgram? redeem = some (ver, program)) (active : flags.witness = true)
    (later : ver ≠ 0)
    (ret : BuiltWith true p live old fs vm pair main alt r m at_.script (word sig.length) at_.cap s
      (some (nestedWords at_.script cap ver program.length)) o)
    (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (enough : 10000 * F + spare ≤ H.room s.mem) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨⟨text, read⟩, some'⟩ := h.nested_text only found
  have ready := h.nested_called (fee := F) (need := need + 248) (spare := spare)
    (extra := fun J heap => ProgramInputs p ⟨coins.map Coin.output, i, tx⟩
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ (given sig pk at_.script at_.cap r) (headless vm J)
        heap 1 False) only found ret arrival wide
    (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) g.deep
    (by have := h.short.1; have := Nat.mul_le_mul_right F this; omega)
    (h.witness_facts g.image more w False.elim ret arrival wide
      ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩ rfl rfl rfl)
    (steady := fun _ _ _ _ h same => h.thin same)
  obtain ⟨input, full⟩ := h.later_at (ra := ra) w ret arrival wide text read some'
  refine (execute_later_nested_accepts (base := base) (F := F) (need := need) (c := c)
    (S := given sig pk at_.script at_.cap r) (pl := ⟨vm, main, alt, pair, 2, 0, 0, 0, 0, 1003⟩)
    (w := opening a r vm pair J spare) g.runtime more.calls rfl rfl rfl ?_
    g.more copy ordered selected spent left.symm right.symm only lock found
    later (h.witness active).1 active ⟨rfl, rfl⟩ h.area.2 (by
      have := g.more 24 (by decide)
      unfold laterNestedBudget laterBudget
      unfold nestedBudget at rich
      dsimp only [opening]
      omega) input full ready).mono fun t done => h.judged done.run done.verdict
  refine fun version pl' script _ at₁ small => g.price _ rfl rfl (fun J heap h => ?_) small le_rfl
    le_rfl
  have := h.whole.inputs.spend.body
  rw [← at₁] at this
  exact this.symm

end BtcLean.Impl.ISA.X86.NewEngine
