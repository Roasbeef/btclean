import BtcLean.Impl.ISA.RV64.LoopHashInput
import BtcLean.Impl.ISA.RV64.LoopPlainEnding
import BtcLean.Impl.ISA.RV64.LoopWhole

/-!
  # Any P2SH input in btcd on RV64

  The output script has the P2SH form. The input script and the redeem script are
  arbitrary. If the input script is empty, then the engine starts at the output
  script.

  Checked claims:
  * Execute returns nil if and only if the Script rule accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (isPayToScriptHash isPushOnly verifyScript witnessProgram? eval SpendContext)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {S : Scripts} {link : Word} {w : Turn} {s : State}
  {spare big : Nat} {ex : List (Word × Nat)} {F : (Word → Prop) → Memory → Prop}
  {Good : List (List UInt8) → Prop}
  {Rule : List UInt8 → List (List UInt8) → Prop}

/-- The loop from the first script that is not empty. -/
theorem hash_exits (N : ∀ i < 2, StepNeeds (Job.at_ j S i) lib)
    (E : Ending j lib S spare ex F Good Rule) (T : TurnNeeds j lib S) (P : HashNeeds j lib S)
    (left : ∀ stack, evalList j.ctx [(S 0).1] [] = .ok stack → Good stack)
    (first : j.pl.index = 0) (top : 48 ≤ w.a.top)
    (h : Round (Job.at_ j S (nextIndex S 0 2)) w link s)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (facts : F w.I s.mem) (free : Widens j w ex)
    (cap : readLE s.mem (j.pl.vm + 144) 8 = 2) (records : Span (Seen j.p w.I) j.pl.table 48)
    (copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big) (rich : redeemBudget j S spare big ≤ w.spare) :
    Served j.p lib (Over (Job.at_ j S (nextIndex S 0 2)) w link
      (ex ++ stretchWords (Job.at_ j S (nextIndex S 0 2)) w)
        (RedeemedBy Rule j.ctx (S 1).1 (evalList j.ctx [(S 0).1] [])) s.mem) s := by
  by_cases none : (S 0).1 = []
  swap
  · have eq : nextIndex S 0 2 = 0 := ite_eq_right fun yes => none yes.2
    rw [eq] at h ⊢
    exact input_exits (N 0 (by decide)) (N 1 (by decide)) E T P left first top h fresh none facts
      free cap records copy rich
  have eq : nextIndex S 0 2 = 1 := ite_eq_left ⟨by decide, none⟩
  rw [eq] at h ⊢
  have bad : ¬RedeemedBy Rule j.ctx (S 1).1 (evalList j.ctx [(S 0).1] []) := by
    rw [none, evalList, Script.Interpreter.run_nil]
    exact id
  obtain ⟨e, fails⟩ := P.empty
  refine (runs (N 1 (by decide)) (T.toEndNeeds.at_ (i := 1) (by omega)) (by omega) (by
    unfold redeemBudget at rich
    change j.H.charge 24 ≤ _
    omega) (by
    rw [fresh.2]
    exact List.length_pos_iff.mpr P.some) h).mono fun t out => ?_
  rcases out with ⟨_, _, broke⟩ | ⟨w1, good, _⟩
  · exact (broke.exits bad).wider (fun _ => List.mem_append_right _) Iff.rfl
  rw [fresh.1, fresh.2] at good
  have passes : evalList j.ctx [(S 1).1] [] = .ok w1.st.stack := by
    rw [evalList]
    exact good ▸ rfl
  exact absurd (fails.symm.trans passes) nofun

/-- Execute returns the verdict of the three scripts. -/
theorem execute_redeemed (N : ∀ i < 2, StepNeeds (Job.at_ j S i) lib)
    (E : Ending j lib S spare ex F Good Rule) (T : TurnNeeds j lib S) (P : HashNeeds j lib S)
    (left : ∀ stack, evalList j.ctx [(S 0).1] [] = .ok stack → Good stack)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (first : j.pl.index = 0) (top : 48 ≤ w.a.top)
    (h : Called (Job.at_ j S (nextIndex S 0 2)) w link s)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (facts : F w.I s.mem) (free : Widens j w ex)
    (cap : readLE s.mem (j.pl.vm + 144) 8 = 2) (records : Span (Seen j.p w.I) j.pl.table 48)
    (copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big) (rich : redeemBudget j S spare big ≤ w.spare) :
    Served j.p lib (Returned j w link
      (RedeemedBy Rule j.ctx (S 1).1 (evalList j.ctx [(S 0).1] [])) s) s := by
  refine Served.block (h.starts own T.loop T.version top) fun u ⟨round, writes, saved⟩ => ?_
  have before := h.ready
  have ready := round.ready
  have away : ∀ x, w.a.Off x → u.mem x = s.mem x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact before.frame.held.off_base off (by omega)
  have read := before.holds.engine.read
  have still := area_still before.holds away
  have amount : (j.pl.vm + 416, 8) ∈ fixedWords j.pl.vm := by simp [fixedWords]
  have fields := fields_same read.1 (before.holds.engine.fixed _ amount)
    (fun x mem => away x (before.frame.off x mem)) still
  have list := area_still before.holds away (j.pl.vm + 128, 40) (.head _)
  have facts1 : F w.I u.mem := E.steady read.1 _ _ _ _ facts
    (fun x mem => ⟨mem, away x (before.frame.off x mem)⟩) fields
  have cap1 : readLE u.mem (j.pl.vm + 144) 8 = 2 := by
    have := read_part list (read.field 128 40 (by decide)).1 (off := 16) (k := 8) (by decide)
    rw [BitVec.add_assoc] at this
    exact this.trans cap
  exact (hash_exits N E T P left first top round fresh facts1 free cap1 records copy rich).bind
      fun t L =>
    Served.block ((Widens.next (ctx := (Job.at_ j S (nextIndex S 0 2)).ctx)
      (pl := (Job.at_ j S (nextIndex S 0 2)).pl) free rfl).returns
        (j := Job.at_ j S (nextIndex S 0 2)) own before top writes ready saved L)
      fun _ done => .done ⟨done.pc, done.stack, done.thread, done.verdict, done.spent⟩

/-- Execute accepts a P2SH input exactly if the consensus rule does. The input has
no witness program. -/
theorem execute_scriptHash {ctx : SpendContext} {witness : List (List UInt8)}
    (N : ∀ i < 2, StepNeeds (Job.at_ j S i) lib)
    (R : ∀ arr x, arr.toNat % 8 = 0 → x.bytes.length ≤ 520 →
      StepNeeds (Job.redeem (Job.at_ j S 1) arr x) lib)
    (T : TurnNeeds j lib S) (P : HashNeeds j lib S)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteBase, btcdRV64Execute))
    (first : j.pl.index = 0) (top : 48 ≤ w.a.top)
    (h : Called (Job.at_ j S (nextIndex S 0 2)) w link s)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (plain : readLE s.mem (j.pl.vm + 392) 8 = 0)
    (cap : readLE s.mem (j.pl.vm + 144) 8 = 2) (records : Span (Seen j.p w.I) j.pl.table 48)
    (copy : ∀ n ≤ 1000, j.H.charge (24 * n) ≤ big) (rich : hashBudget j S big ≤ w.spare)
    (checker : j.ctx.checker = ctx.signatureChecker none none) (size : (S 0).1.length ≤ 10000)
    (push : isPushOnly (S 0).1 = true) (active : j.ctx.flags.p2sh = true)
    (lock : isPayToScriptHash (S 1).1 = true)
    (bare : j.ctx.flags.witness = false ∨ witness = [] ∧ ∀ redeem rest,
      eval j.ctx.flags .base (ctx.signatureChecker none none) 0 (S 0).1 [] = .ok (redeem :: rest) →
        witnessProgram? redeem = none) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags ctx (S 0).1 (S 1).1 witness = .ok ()) s) s := by
  have done := execute_redeemed N (alone_ends T P first R) T P (fun _ _ => trivial) own first
    top h fresh plain (.inl rfl) cap records copy rich
  rw [redeemedBy_alone] at done
  have base := T.base.1
  obtain ⟨⟨flags, version, check, script⟩, eq⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [eq] at checker active bare base done ⊢
  dsimp only at checker active bare base ⊢
  subst checker base
  rw [redeemed_iff size push active lock bare] at done
  exact done

end BtcLean.Impl.ISA.RV64.Loop
