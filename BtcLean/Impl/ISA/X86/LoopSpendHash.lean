import BtcLean.Impl.ISA.X86.LoopPayToHash
import BtcLean.Impl.ISA.X86.LoopWhole

/-!
  # Execute on a P2SH input on x86-64

  Checked claims:
  * For a P2SH input with any input script and any redeem script Execute returns
    nil if and only if the Script rule accepts the three scripts.
  * For an input script with only pushes and no witness program this is the
    verdict of `scriptCheck` on the input.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {j : Job} {lib : Library} {w : Turn} {link : Word} {s : State}
  {d e k fee c spare : Nat} {S : Scripts} {F : Word → (Word → Prop) → Memory → Prop}
  {ex : List (Word × Nat)}
  {Good : List (List UInt8) → Prop} {Rule : List UInt8 → List (List UInt8) → Prop}

/-- A new engine for a P2SH input starts with an empty stack. Execute returns nil if and only
if the rule for the input script, the output script and the redeem script holds. -/
theorem execute_redeemed (N : RedeemNeeds j lib d e k fee c S)
    (E : Ending j lib S ex spare F Good Rule) (spared : Spared j ex)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * j.fee + spare + j.H.charge 96 + 4 * j.H.charge 24 + c ≤ w.spare)
    (h : Called (j.script S (nextIndex S 0 2)) w link s) (facts : F w.g w.I s.mem)
    (leaves : ∀ stack, evalList j.ctx [(S 0).1] [] = .ok stack → Good stack)
    (limit : readLE s.mem (j.pl.vm + 144) 8 = 2) :
    Served j.p lib (Returned j w link
      (RedeemedBy Rule j.ctx (S 1).1 (evalList j.ctx [(S 0).1] [])) s) s := by
  have first := h.ready
  refine (execute_over (j := j.script S (nextIndex S 0 2)) (N.turn.script _).toTurnCode own
    N.turn.version top h spared fun u round away => ?_).mono
    fun t done => ⟨done.run, done.verdict, done.spent⟩
  have keep (q : Word × Nat) (mem : q ∈ stillWords j.pl.vm) : ∀ x, Hits q x → u.mem x = s.mem x :=
    area_still first.holds away q mem
  have fits := first.holds.engine.read
  have inputs : ∀ x, w.I x → u.mem x = s.mem x := fun x mem => away x (first.frame.off x mem)
  have facts1 : F w.g w.I u.mem := E.steady fits.1 _ _ _ _ _ facts
    (fun x mem => ⟨mem, inputs x mem⟩)
    (fields_same fits.1 (first.holds.engine.fixed (j.pl.vm + 416, 8) (by
      change _ ∈ fixedWords j.pl.vm
      simp [fixedWords])) inputs keep)
  have limit1 : readLE u.mem (j.pl.vm + 144) 8 = 2 := by
    have := read_part (keep (j.pl.vm + 128, 40) (.head _))
      (fits.field 128 40 (by decide)).1 (off := 16) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans limit
  by_cases none : (S 0).1 = []
  · rw [show nextIndex S 0 2 = 1 from ite_eq_left ⟨by decide, none⟩] at round ⊢
    have empty : evalList j.ctx [(S 0).1] [] = .ok [] := by
      rw [none, single_script, Interpreter.run_nil]
      rfl
    rw [empty]
    exact redeem_over (j := j) (items := []) (q := 0) N E top (by decide) ⟨fresh.2, fresh.1⟩
      (by omega) round facts1 (leaves _ empty) limit1 fun some => absurd rfl some
  rw [show nextIndex S 0 2 = 0 from ite_eq_right fun yes => none yes.2] at round ⊢
  rw [single_script] at leaves ⊢
  have same : stackOf (Interpreter.run { j.ctx with script := (S 0).1 } ((S 0).1.drop w.pos) w.st) =
      stackOf (Interpreter.run { j.ctx with script := (S 0).1 } (S 0).1 (.initial [] 0)) := by
    rw [fresh.1, fresh.2]
    rfl
  rw [← same] at leaves ⊢
  exact input_over (j := j) N E top (by decide) rich (by
    rw [fresh.2]
    exact List.length_pos_iff.mpr none) round facts1 leaves limit1

/-- Without a witness program the redeem script runs on the items below it. -/
theorem execute_redeem (N : RedeemNeeds j lib d e k fee c S)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdAMD64ExecuteBase, btcdAMD64Execute))
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 64 ≤ w.a.top)
    (rich : 543 * j.fee + j.H.charge 96 + 6 * j.H.charge 24 + c ≤ w.spare)
    (h : Called (j.script S (nextIndex S 0 2)) w link s)
    (plain : readLE s.mem (j.pl.vm + 392) 8 = 0) (limit : readLE s.mem (j.pl.vm + 144) 8 = 2) :
    Served j.p lib (Returned j w link
      (Redeemed j.ctx (S 1).1 (evalList j.ctx [(S 0).1] [])) s) s :=
  (execute_redeemed N (plain_ends N) .none own fresh top (by omega) h plain (fun _ _ => trivial)
    limit).mono fun _ done =>
      ⟨done.run, done.verdict.trans (redeemedBy_alone _), done.spent⟩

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
