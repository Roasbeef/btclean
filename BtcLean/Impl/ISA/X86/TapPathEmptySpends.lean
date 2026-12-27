import BtcLean.Impl.ISA.LoopTaprootCases
import BtcLean.Impl.ISA.X86.LeafTools
import BtcLean.Impl.ISA.X86.TapPathEmpty
import BtcLean.Impl.ISA.X86.TapPathEngine

/-!
  # Spends of a Taproot output without a witness in btcd on x86-64

  Checked claims:
  * Every call of verifyWitnessProgram for a Taproot output and an empty witness
    returns an error.
  * For every such spend, NewEngine returns an engine, and Execute agrees with
    the full Script check. The check rejects the spend.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode Fees taken taken_covers)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify)
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize

section Check

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {vm wit prog : Word} {need room low d : Nat}

/-- Every later call without a witness returns an error. -/
theorem empty_decides
    (names : readLE m (vm + 392) 8 = prog ∧ readLE m (vm + 400) 8 = 32 ∧
      readLE m (vm + 384) 8 = 1) (some_ : prog ≠ 0) (fixed : Span I vm 128)
    (active : readLE m vm 4 &&& 65536 ≠ 0) (plain : readLE m (vm + 82) 1 = 0)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (error : ErrorCode p lib H d I m) (tables : Opcodes p I m)
    (cached : ∀ heap, low ≤ H.room heap → writerAssert.Cached p H heap)
    (stack : 392 + d ≤ need) :
    Decides p lib H vm wit need 0 room low (H.charge 24) False I m := by
  intro J depth first s same words enter deep own entry some' left
  have from_ : ∀ x, I x → J x ∧ first x = m x := fun x mem =>
    ⟨(same x mem).1, (enter.frame.same x (same x mem).1).symm.trans (same x mem).2⟩
  have low1 (off n : Nat) (fits : off + n ≤ 128) :
      readLE s.mem (vm + word off) n = readLE m (vm + word off) n :=
    Taproot.read_kept (fun x mem => (same x mem).2) (fixed.field off n fits)
  have flags := low1 0 4 (by decide)
  rw [show vm + word 0 = vm from BitVec.add_zero _] at flags
  refine (emptyRun (prog := prog) enter (code.steady from_) user (error.steady tables from_)
    (cached _ some') own (by omega) entry
    ⟨(words 392 (by decide)).trans names.1, (words 400 (by decide)).trans names.2.1⟩ some_
    ((words 384 (by decide)).trans names.2.2) ((low1 82 1 (by decide)).trans plain)
    (by rw [flags]; exact active) left).mono fun t ⟨back, effect, bad⟩ => ?_
  exact ⟨back, effect.mono fun q mem => ⟨q, List.mem_append_right _ mem, .refl q⟩,
    ⟨fun zero => bad zero, False.elim⟩, fun zero => absurd zero bad⟩

end Check

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit : Word}
  {wcap spare base F need : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {lib : Library} {fee : Fees} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin}

/-- For every spend of a Taproot output without a witness, Execute agrees with the full Script check
on every engine that NewEngine returns. -/
theorem empty_agrees {J : Word → Prop} {vm pair main alt x : Word} {o : Word × Word} {s : State}
    (h : EngineBase p live I respond a m r f old fs ra (sig := []) (pk := versionOneScript key) at_
      flags ⟨coins.map Coin.output, i, tx⟩)
    (active : flags.witness = true ∧ flags.taproot = true)
    (g : TapSupplies p lib H a fee I m tx.body base F need)
    (ret : Rested false I vm pair main alt r x m at_.script (word ([] : List UInt8).length) at_.cap
      s (some (nativeWords r 1 key.length)) o)
    (arrival : Loop.Arrival p H a (r 14) J vm pair main alt s.mem) (wide : ∀ x, I x → J x)
    (room : 34 * F + spare ≤ H.room s.mem)
    (opened : TapOpened p ⟨coins.map Coin.output, i, tx⟩ flags vm (r 0 + 2) (r 1 + -2) wit key []
      wcap (taken vm pair J) s.mem)
    (rich : tapBudget H base (H.charge 24) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = []) :
    Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  have ⟨deep, cached⟩ := TapSupplies.bounds (ctx := ⟨coins.map Coin.output, i, tx⟩) g flags
  have same := ret.carry wide
  refine tap_agrees (tall := need) (V := False) h active g ret arrival wide room opened ?_
    (taproot_empty ..) (by omega) rich selected coined ordered left right witness
  exact empty_decides (prog := r 0 + 2)
    ⟨opened.names.2.1, opened.names.2.2.1.trans (by rw [opened.size]; rfl), opened.names.1⟩
    opened.input.some.1 opened.fixed (by rw [opened.flags]; exact taproot_flag active.2)
    opened.spend.mark (g.code.steady same) g.between.user
    ((g.image.error g.runtime).steady g.between.opcodes same)
    (g.between.steady same).opcodes cached (by omega)

/-- For every spend of a Taproot output without a witness, NewEngine returns an engine, and
Execute agrees with the full Script check. -/
theorem TapCaller.spends_empty
    (h : TapCaller p live I respond H a (34 * F + spare) m r f old fs ra n rows row itab obj method
      out wit [] wcap key at_ flags ⟨coins.map Coin.output, i, tx⟩)
    (g : TapSupplies p lib H a fee I m tx.body base F need)
    (rich : tapBudget H base (H.charge 24) ≤ spare)
    (selected : tx.body.inputs.val[i]? = some input) (coined : coins[i]? = some coin)
    (ordered : coins.length = tx.body.inputs.val.length) (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = versionOneScript key)
    (witness : tx.inputWitness i = []) :
    ∃ vm pair main alt q s, ReturnedFetched p live respond old fs vm pair main alt r f m at_.script
        at_.cap (nativeWords r 1 key.length) n row obj method out q s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.returns
  obtain ⟨arrival, room⟩ := h.later vm pair main alt q s ret
  have wide : ∀ x, I x → withCell r q I x := fun _ => .inl
  exact ⟨vm, pair, main, alt, q, s, ret, empty_agrees h.toEngineBase h.active g
    (h.rested (fetched_done ret).1) arrival wide room (h.opened ret arrival (taken_covers wide))
    rich selected coined ordered left right witness⟩

end BtcLean.Impl.ISA.X86.WitnessTap
