import BtcLean.Impl.ISA.X86.LoopPayToHash
import BtcLean.Impl.ISA.X86.LoopWhole

/-!
  # Execute on a P2SH input on x86-64

  Checked claims:
  * Execute returns nil exactly if the loop has a good outcome.
  * For a P2SH input with any input script and any redeem script Execute returns
    nil if and only if the Script rule accepts the three scripts.
  * For an input script with only pushes and no witness program this is the
    verdict of `scriptCheck` on the input.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {s : State}
  {d e k fee c : Nat} {S : Scripts} {good : Prop}

/-- Execute calls the loop and returns the verdict of its outcome. -/
theorem execute_outcome (T : TurnCode j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (version : ∀ I m, j.extra I m → readLE m (j.pl.vm + 80) 2 = 0) (legacy : j.pl.tap = 0)
    (top : 64 ≤ w.a.top) (h : Called j w link s)
    (go : ∀ u, Round j w (btcdAMD64ExecuteBase + word 48) u →
      (∀ x, w.a.Off x → u.mem x = s.mem x) →
      Served j.p lib (Outcome j w (btcdAMD64ExecuteBase + word 48) good u) u) :
    Served j.p lib (Returned j w link good s) s := by
  have first := h.ready
  have user := (T.clear _ _ first.extra).needs.slices.user
  refine Served.block (h.starts user own T.loop version top) fun u ⟨round, writes, saved⟩ => ?_
  have ready := round.step.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact first.frame.held.off_base off (by omega)
  refine (go u round away).bind fun t out => ?_
  change Served j.p lib _ t
  rcases out with ⟨bad, run, err, cost, spent⟩ | ⟨items, ctx, pl, w', m, verdict, F⟩
  · obtain ⟨same, frame⟩ := ready.stretch spent
    have link1 := (ready.stretch_word (off := 56) (n := 8) spent (.inr (by decide))
      (show 56 + 8 ≤ w.a.top by omega)).trans saved
    exact Served.block (returns user h.canonical own first top writes ready link1 same frame run
      (iff_of_false err bad) ⟨cost, spent.wider (fun _ mem => .tail _ mem) le_rfl⟩)
      fun _ done => .done done
  obtain ⟨sameA, sameG⟩ := F.same
  have last := F.halted.ready
  obtain ⟨_, after⟩ := F.halted.spent
  have others := (last.turn_kept after).2
  have area : UserSpan j.p.readable (w.a.sp + 8) 8 :=
    user.read (first.frame.held.high (off := 8) (n := 8) first.frame.held.read (by omega))
  refine (F.halted.leaves (clean := false) ⟨T.code, T.loop, T.clear, T.error, T.deep⟩ C
    (by rw [sameA]; exact top) ?_ (by decide) F.room fun heap one two => ?_).bind fun v L => ?_
  · have := T.deep
    have : j.need + 256 ≤ w'.a.depth := last.area.1
    omega
  · refine rules_base (j := j.next ctx pl) last.holds.engine
      (fun x mem => (one x mem).trans (F.halted.kept.1 x mem))
      (fun x mem => (two x mem).trans (others x mem)) (F.place.2.2.2.1.trans legacy) ?_
    change readLE m (pl.vm + 392) 8 = 0
    rw [F.place.1]
    exact F.plain
  change Served j.p lib _ v
  obtain ⟨cost, before⟩ := F.spent
  obtain ⟨more, then_⟩ := L.spent
  rw [sameA] at then_
  have total : GoSpent j.H w.a.sp ((w.a.sp, 24) :: stretchWords j w) _ u.mem v.mem :=
    (before.wider (fun _ mem => .tail _ mem) le_rfl).trans (then_.wider (fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · have := turn_words (j := j.next ctx pl) (w := w) mem
        rw [F.place.words] at this
        exact .tail _ this) le_rfl)
  obtain ⟨same, frame⟩ := loop_kept ready (by omega) total
  have link1 : readLE v.mem (w.a.sp + word 56) 8 = link := by
    have one := L.words 56 (by decide) (by rw [sameA]; omega)
    rw [sameA] at one
    exact (one.trans (ready.stretch_word (off := 56) (n := 8) before (.inr (by decide))
      (show 56 + 8 ≤ w.a.top by omega))).trans saved
  exact Served.block (returns user h.canonical own first top writes ready link1 same frame
    (by have := L.run; rwa [sameA, sameG] at this) (L.verdict.trans verdict.symm) ⟨_, total⟩)
    fun _ done => .done done

/-- A new engine for a P2SH input starts with an empty stack. Execute returns nil
if and only if the Script rule accepts the three scripts. -/
theorem execute_redeem (N : RedeemNeeds j lib d e k fee c S)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * j.fee + j.H.charge 96 + 6 * j.H.charge 24 + c ≤ w.spare)
    (h : Called (j.script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) (limit : readLE s.mem (j.pl.vm + 144) 8 = 2) :
    Served j.p lib (Returned j w link
      (Redeemed j.ctx (S 1).1 (evalList j.ctx [(S 0).1] [])) s) s := by
  have first := h.ready
  refine (execute_outcome (j := j.script S (nextIndex S 0 2)) (N.turn.script _).toTurnCode N.check
    own N.turn.version N.turn.base.2 top h fun u round away => ?_).mono
    fun t done => ⟨done.run, done.verdict, done.spent⟩
  have keep (q : Word × Nat) (mem : q ∈ stillWords j.pl.vm) : ∀ x, Hits q x → u.mem x = s.mem x :=
    area_still first.holds away q mem
  have fits := first.holds.engine.read
  have plain1 : readLE u.mem (j.pl.vm + 392) 8 = 0 := by
    have := read_part (keep (j.pl.vm + 384, 48) (.tail _ (.tail _ (.head _))))
      (fits.field 384 48 (by decide)).1 (off := 8) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans plain
  have limit1 : readLE u.mem (j.pl.vm + 144) 8 = 2 := by
    have := read_part (keep (j.pl.vm + 128, 40) (.head _))
      (fits.field 128 40 (by decide)).1 (off := 16) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans limit
  by_cases none : (S 0).1 = []
  · rw [show nextIndex S 0 2 = 1 from ite_eq_left ⟨by decide, none⟩] at round ⊢
    refine (redeem_outcome (items := []) (q := 0) N top (by decide) ⟨fresh.2, fresh.1⟩ (by omega)
      round plain1 limit1 fun some => absurd rfl some).mono fun v out => out.congr ?_
    rw [none, single_script, Interpreter.run_nil]
    exact Iff.rfl
  rw [show nextIndex S 0 2 = 0 from ite_eq_right fun yes => none yes.2] at round ⊢
  refine (input_outcome N top (by decide) rich (by
    rw [fresh.2]
    exact List.length_pos_iff.mpr none) round plain1 limit1).mono fun v out => out.congr ?_
  rw [fresh.1, fresh.2, single_script]
  exact Iff.rfl

/-- Execute gives the verdict of the rule for a P2SH input without a witness
program. The input script has only pushes, and the redeem script is any script. -/
theorem execute_scriptHash {flags : Script.Flags} {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {some : List UInt8} (N : RedeemNeeds j lib d e k fee c S)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * j.fee + j.H.charge 96 + 6 * j.H.charge 24 + c ≤ w.spare)
    (h : Called (j.script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) (limit : readLE s.mem (j.pl.vm + 144) 8 = 2)
    (ctx : j.ctx = ⟨flags, .base,
      SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none, some⟩)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = .some input) (spent : coins[i]? = .some coin)
    (left : input.scriptSig.code.val = (S 0).1)
    (right : coin.output.scriptPubKey.code.val = (S 1).1) (size : (S 0).1.length ≤ 10000)
    (push : isPushOnly (S 0).1 = true) (active : flags.p2sh = true)
    (legacy : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        (S 0).1 [] = .ok (redeem :: rest) → witnessProgram? redeem = none) :
    Served j.p lib (Returned j w link (scriptCheck flags coins i tx = true) s) s := by
  refine (execute_redeem N own fresh top rich h plain limit).mono
    fun t done => ⟨done.run, done.verdict.trans ?_, done.spent⟩
  rw [ctx]
  exact redeemed_check ordered selected spent left right size push active N.lock legacy some

end BtcLean.Impl.ISA.X86.Loop
