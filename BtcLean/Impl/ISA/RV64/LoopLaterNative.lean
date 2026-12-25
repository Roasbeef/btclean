import BtcLean.Impl.ISA.RV64.LoopInput
import BtcLean.Impl.ISA.RV64.LoopLaterRun
import BtcLean.Impl.ISA.RV64.LoopNative

/-!
  # Execute for an output with a later witness version on RV64

  The output script is a witness program with a version from 1 to 16. This module covers
  each such program that starts no script. Only a spend of a Taproot output under the
  Taproot rule is not here. The input script is empty: NewEngine rejects any other one.

  Checked claims:
  * Execute returns nil if and only if the program is a true item.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessStart (AcceptCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script

set_option maxRecDepth 100000

/-- The machine is at the entry of Execute with a new engine for the output script
`(S 1).1`. The input script is empty. The engine holds the witness program of the version
`n`, and the witness of the input has `count` items. -/
structure LaterCall (j : Job) (S : Scripts) (w : Turn) (link : Word) (index : Nat) (prog : Word)
    (program : List UInt8) (n : Nat) (wit : Word) (count room : Nat) (s : State) : Prop where
  /-- The registers, the stack and the engine. -/
  called : Called (Job.at_ j S 1) w link s
  /-- The list has two scripts, and the first one is empty. -/
  list : j.pl.count = 2 ∧ j.pl.index = 0 ∧ (S 0).1 = []
  /-- The engine is new. -/
  fresh : w.st = .initial [] 0 ∧ w.pos = 0
  /-- The program and the slice of the witness. -/
  program : LaterInput j.p j.pl.vm index prog program n wit count room w.I s.mem
  /-- The caller owns the frame of Execute. -/
  top : 48 ≤ w.a.top
  /-- The heap for the steps after the script. -/
  rich : laterBudget j.H ≤ w.spare

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {depth cost inner e sum room count n : Nat} {w : Turn} {mark : Word}
  {link prog wit : Word} {program : List UInt8} {s : State}

/-- Execute runs the output script and returns the verdict of the rule. -/
theorem execute_later (N : StepNeeds (Job.at_ j scripts 1) lib) (T : EndNeeds j lib scripts)
    (C : ∀ v m, j.extra v.I m → CheckCode (ground j v m) lib)
    (L : ∀ v m, j.extra v.I m → AcceptCode (ground j v m) lib) (deep : 424 ≤ j.need)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (zero : ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = 0) (tap : j.pl.tap = 0)
    (found : witnessProgram? (scripts 1).1 = some (n, program))
    (U : Unstarted j.ctx.flags n program false)
    (h : LaterCall j scripts w link index prog program n wit count room s) :
    Served j.p lib (Returned j w link (castToBool program = true) s) s := by
  obtain ⟨two, first, _⟩ := h.list
  have called := h.called
  have top := h.top
  obtain ⟨start, pos⟩ := h.fresh
  obtain ⟨shape, small, _, high⟩ := later_shape found U.1
  refine Served.block (called.starts own T.loop T.version top)
    fun u ⟨round, writes, saved⟩ => ?_
  have ready := called.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ready.frame.held.off_base off (by omega)
  have inside : w.pos < (scripts 1).1.length := by
    rw [pos, shape]
    exact Nat.succ_pos _
  have fields := area_still ready.holds away (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _)))
  have A := h.program.steady ready.holds.engine.read.1
    (fun x mem => ⟨mem, away x (ready.frame.off x mem)⟩) fun x hit =>
      fields x (Part.head (a := j.pl.vm + 384) (k := 32) (n := 48) (by decide) _ hit)
  refine (later_runs (j := Job.at_ j scripts 1) N (T.at_ (by omega)) C L deep A U
    ⟨small, high⟩ ?_ round inside top two tap (.inl ⟨rfl, zero⟩) nofun h.rich).bind fun t D => ?_
  · have left := evalList_later (ctx := j.ctx) (stack := []) found U.1 (by decide)
    rw [start, pos]
    change (Interpreter.run { j.ctx with script := (scripts 1).1 } (scripts 1).1
      (.initial [] 0)).map (·.stack) = _
    rw [evalList] at left
    cases result : Interpreter.run { j.ctx with script := (scripts 1).1 } (scripts 1).1
      (.initial [] 0) with
    | error e => rw [result] at left; cases left
    | ok st =>
      rw [result] at left
      exact left
  refine Served.block (returns (j := Job.at_ j scripts 1) own ready top writes round.ready saved
    D.pc D.stack D.thread D.verdict D.spent) fun _ done => .done
      ⟨done.pc, done.stack, done.thread, done.verdict, done.spent⟩

/-- The code of verifyWitnessProgram and of its callees for such a program. -/
theorem LoopNeeds.accepts_code
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (own : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram)) :
    ∀ v m, j.extra v.I m → AcceptCode (ground j v m) lib := fun v m extra => by
  have G := N.given _ _ extra
  have text := G.image.texts
  exact {
    self := own _ _ extra
    save := LoopImage.save (G := idle j v.I m) G.image N.calls
    barrier := ⟨G.image.barrier.2.1, G.image.barrier.1, G.image.barrier.2.2⟩
    equal := text _ (by in_image)
    equalJump := text _ (by in_image)
    scalar := ⟨⟨by have := Execute.vectorFlag.isLt; omega, fun i lt => by
      obtain rfl : i = 0 := by omega
      rw [show Execute.vectorFlag + BitVec.ofNat 64 0 = Execute.vectorFlag from BitVec.add_zero _]
      exact ⟨G.image.scalar.1, G.image.scalar.2.1⟩⟩, G.image.scalar.2.2⟩ }

/-- Execute returns nil exactly if `verifyScript` accepts the input. -/
theorem LoopNeeds.later
    (N : LoopNeeds j lib S V E spend index scripts 0 depth cost inner e sum)
    (own : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram))
    (h : LaterCall j scripts w link index prog program n wit count room s)
    (found : witnessProgram? (scripts 1).1 = some (n, program))
    (U : Unstarted j.ctx.flags n program false) (active : j.ctx.flags.witness = true)
    (witness : List (List UInt8)) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (scripts 0).1 (scripts 1).1 witness = .ok ()) s) s := by
  obtain ⟨two, first, none⟩ := h.list
  have deep := N.deep
  rw [none, propext (later_native_rule found U active)]
  exact execute_later (N.listed (by rw [two]; decide)) N.turns.toEndNeeds N.checked
    (N.accepts_code own) (by omega) N.entered (fun I m extra => (N.given I m extra).marked.2)
    N.rules.2 found U h

/-- Execute returns nil exactly if the consensus rule accepts the input `index` of the
transaction, which spends the coin `coin`. The witness is arbitrary. -/
theorem LoopNeeds.later_accepts {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (N : LoopNeeds j lib S V E ⟨coins.map Coin.output, index, tx⟩ index scripts 0 depth cost inner
      e sum)
    (own : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64VerifyWitnessProgramBase, btcdRV64VerifyWitnessProgram))
    (h : LaterCall j scripts w link index prog program n wit count room s)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (found : witnessProgram? (scripts 1).1 = some (n, program))
    (U : Unstarted j.ctx.flags n program false) (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins index tx = true) s) s := by
  have done := N.later own h found U active (tx.inputWitness index)
  rw [propext (scriptCheck_iff ordered selected spent sig pk)]
  exact done

end BtcLean.Impl.ISA.RV64.Loop
