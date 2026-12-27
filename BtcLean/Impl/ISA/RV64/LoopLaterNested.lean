import BtcLean.Impl.ISA.RV64.LoopLaterNative
import BtcLean.Impl.ISA.RV64.LoopNestedEnding

/-!
  # Execute for a later witness version inside P2SH on RV64

  The output has the P2SH form, and the input script is the canonical push of a redeem
  script that is a witness program with a version from 1 to 16. No such program starts a
  script, because the Taproot rule does not hold inside P2SH. NewEngine rejects each other
  input script for such a redeem script.

  Checked claims:
  * Execute returns.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessStart (AcceptCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

set_option maxRecDepth 100000

/-- The machine is at the entry of Execute with a new engine for the input script
`(S 0).1` and the output script `(S 1).1`. The engine holds the witness program of the
redeem script, with the version `n`. The witness of the input has `count` items. The
number `big` bounds the heap for a copy of a stack. -/
structure LaterNestedCall (j : Job) (S : Scripts) (w : Turn) (link : Word) (index : Nat)
    (prog : Word) (program : List UInt8) (n : Nat) (wit : Word) (count room big : Nat)
    (s : State) : Prop where
  /-- The registers, the stack and the engine. -/
  called : Called (Job.at_ j S 0) w link s
  /-- The list has two scripts, and the engine starts at the first one. -/
  list : j.pl.count = 2 ∧ j.pl.index = 0
  /-- The engine is new. -/
  fresh : w.st = .initial [] 0 ∧ w.pos = 0
  /-- The program and the slice of the witness. -/
  program : LaterInput j.p j.pl.vm index prog program n wit count room w.I s.mem
  /-- The list has no room for a third script. -/
  cap : readLE s.mem (j.pl.vm + 144) 8 = 2
  /-- The list is an input. -/
  records : Span (Seen j.p w.I) j.pl.table 48
  /-- The caller owns the frame of Execute. -/
  top : 48 ≤ w.a.top
  /-- A copy of the stack fits the heap. -/
  copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big
  /-- The heap for all scripts. -/
  rich : redeemBudget j S (laterBudget j.H) big ≤ w.spare

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {depth cost inner e sum room count n i big : Nat} {w : Turn} {mark : Word}
  {link prog wit : Word} {program redeem : List UInt8} {s : State}

/-- The redeem script leaves the program, and the program decides. -/
theorem later_ends (T : TurnNeeds j lib scripts) (P : HashNeeds j lib scripts)
    (first : j.pl.index = 0)
    (R : ∀ arr x, arr.toNat % 8 = 0 → x.bytes.length ≤ 520 →
      StepNeeds (Job.redeem (Job.at_ j scripts 1) arr x) lib)
    (L : ∀ v m, j.extra v.I m → AcceptCode (ground j v m) lib) (deep : 424 ≤ j.need)
    (lock : isPayToScriptHash (scripts 1).1 = true)
    (found : witnessProgram? redeem = some (n, program))
    (U : Unstarted j.ctx.flags n program true) :
    Ending j lib scripts (laterBudget j.H) []
      (LaterInput j.p j.pl.vm i prog program n wit count room) (fun stack => stack = [redeem])
      (fun x _ => x = redeem ∧ castToBool program = true) where
  steady fits _ _ _ _ facts same last := facts.steady fits same fun x hit =>
    last x (Part.head (a := j.pl.vm + 384) (k := 32) (n := 48) (by decide) _ hit)
  quiet _ _ _ := .inr ⟨scriptHash_bare lock, fun stack eq x mem => by
    rw [eq] at mem
    exact List.mem_singleton.mp mem ▸ later_bare found U.1⟩
  parses _ _ h := h.1 ▸ later_parses found U.1
  exits {w link x rest m t} stack small top facts _ more := by
    obtain ⟨same, none_⟩ := List.cons.inj stack
    obtain rfl := List.map_eq_nil_iff.mp none_
    obtain ⟨shape, few, _, high⟩ := later_shape found U.1
    have filled : x.bytes ≠ [] := by
      rw [same, shape]
      exact List.cons_ne_nil _ _
    obtain ⟨ready, ⟨none, _⟩ | ⟨arr, lined, free, _, round, spares, cost, turn_⟩⟩ := more
    · exact absurd none filled
    have T1 := (T.at_ (i := 1) (by omega)).redeem arr x
    have kept : LaterInput j.p j.pl.vm i prog program n wit count room
        (fun y => w.I y ∨ Hits (arr, 72) y) t.mem :=
      facts.steady ready.holds.engine.read.1 (fun y mem =>
        ⟨.inl mem, (ready.stretch (turn_spent turn_)).1 y mem⟩) fun y hit =>
          (ready.turn_kept turn_).2 y
            (Part.head (a := j.pl.vm + 384) (k := 32) (n := 48) (by decide) _ hit)
    have left : (Interpreter.run (Job.redeem (Job.at_ j scripts 1) arr x).ctx
        ((Job.redeem (Job.at_ j scripts 1) arr x).ctx.script.drop 0) (.initial [] 0)).map
          (·.stack) = .ok [program, [UInt8.ofNat n]] := by
      have left := evalList_later (ctx := j.ctx) (stack := []) found U.1 (by decide)
      change (Interpreter.run { j.ctx with script := x.bytes } x.bytes
        (.initial [] 0)).map (·.stack) = _
      rw [same]
      rw [evalList] at left
      cases result : Interpreter.run { j.ctx with script := redeem } redeem (.initial [] 0) with
      | error e => rw [result] at left; cases left
      | ok st =>
        rw [result] at left
        exact left
    have done := later_runs (j := Job.redeem (Job.at_ j scripts 1) arr x)
      (w := w.start (Hits (arr, 72)) [] 0 (laterBudget j.H))
      (R arr x lined small) T1.toEndNeeds P.check L deep kept U ⟨few, high⟩ left round
      (List.length_pos_iff.mpr filled) top rfl T.base.2
      (.inr ⟨rfl, fun I m extra => by
        have := P.marked I m extra
        exact fun zero => absurd (this.symm.trans zero) (by decide)⟩) (fun _ => rfl) le_rfl
    exact done.mono fun u D => Over.redeemed (j := Job.at_ j scripts 1) (x := x) (stack := [])
      (ex := []) (D.wider (fun q one => List.mem_append_right _ one)
        ⟨fun yes => ⟨same, yes⟩, fun yes => yes.2⟩) free turn_

/-- Execute returns nil exactly if `verifyScript` accepts the input. -/
theorem LoopNeeds.later_nested
    (N : LoopNeeds j lib S V E spend index scripts 1 depth cost inner e sum)
    (own : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram))
    (h : LaterNestedCall j scripts w link index prog program n wit count room big s)
    (push : (scripts 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (scripts 1).1 = true)
    (found : witnessProgram? redeem = some (n, program))
    (U : Unstarted j.ctx.flags n program true) (p2sh : j.ctx.flags.p2sh = true)
    (active : j.ctx.flags.witness = true) (witness : List (List UInt8)) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (scripts 0).1 (scripts 1).1 witness = .ok ()) s) s := by
  obtain ⟨two, first⟩ := h.list
  have deep := N.deep
  have checker : j.ctx.checker = spend.signatureChecker none none := N.signatures.checker
  have small : redeem.length ≤ 520 := by
    have := (Spend.witnessProgram_shape found).1
    omega
  have start : nextIndex scripts 0 2 = 0 := ite_eq_right fun yes => by
    obtain ⟨op, tail, eq, _⟩ := read_pushEncoding small
    rw [push, eq] at yes
    exact absurd yes.2 (List.cons_ne_nil _ _)
  have P := N.hashed two (scriptHash_empty lock N.rules.1)
  have leaves : evalList j.ctx [(scripts 0).1] [] = .ok [redeem] := by
    rw [push]
    exact evalList_push small
  have called := h.called
  rw [← start] at called
  refine (execute_redeemed (fun i lt => N.listed (by rw [two]; exact lt))
    (later_ends N.turns P first (fun _ _ lined small => N.redeemed lined small)
      (N.accepts_code own) (by omega) lock found U)
    N.turns P (fun stack eq => (Except.ok.inj (leaves.symm.trans eq)).symm) N.entered first h.top
    called h.fresh h.program (.inl rfl) h.cap h.records h.copy h.rich).mono fun t done => ?_
  refine ⟨done.pc, done.stack, done.thread, done.verdict.trans ?_, done.spent⟩
  rw [leaves, push, later_nested_rule found U lock p2sh active j.ctx.script, ← checker]
  change Accepted _ ∧ redeem = redeem ∧ _ ↔ _
  have base := N.rules.1
  obtain ⟨⟨flags, version, checker, script⟩, eq⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [eq] at base ⊢
  dsimp only at base
  subst base
  simp

/-- Execute returns nil exactly if the consensus rule accepts the input `index` of the
transaction, which spends the coin `coin`. The witness is arbitrary. -/
theorem LoopNeeds.later_nested_accepts {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (N : LoopNeeds j lib S V E ⟨coins.map Coin.output, index, tx⟩ index scripts 1 depth cost inner
      e sum)
    (own : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram))
    (h : LaterNestedCall j scripts w link index prog program n wit count room big s)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (push : (scripts 0).1 = pushEncoding redeem) (lock : isPayToScriptHash (scripts 1).1 = true)
    (found : witnessProgram? redeem = some (n, program))
    (U : Unstarted j.ctx.flags n program true) (p2sh : j.ctx.flags.p2sh = true)
    (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins index tx = true) s) s := by
  have done := N.later_nested own h push lock found U p2sh active (tx.inputWitness index)
  rw [propext (scriptCheck_iff ordered selected spent sig pk)]
  exact done

end BtcLean.Impl.ISA.RV64.Loop
