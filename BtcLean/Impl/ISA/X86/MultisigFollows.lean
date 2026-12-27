import BtcLean.Impl.ISA.LoopScriptCode
import BtcLean.Impl.ISA.MultisigFull
import BtcLean.Impl.ISA.Spend.MultisigAnswer
import BtcLean.Impl.ISA.X86.CheckAfter
import BtcLean.Impl.ISA.X86.CheckVerify
import BtcLean.Impl.ISA.X86.MultisigOpcode
import BtcLean.Impl.ISA.X86.MultisigVisit

/-!
  # btcd's x86-64 opcodeCheckMultiSig in the script loop

  The loop calls the function with any stack and any state of a legacy script
  or of a version-zero witness script.
  This joins the run with all operands and the refusals into one statement about
  the Script rule. It covers bare multisig scripts and P2SH.

  Checked claims:
  * The function does what the Script rule for OP_CHECKMULTISIG says, for every
    stack. It returns an error if and only if the rule fails.
  * The dispatcher of the loop may call it for OP_CHECKMULTISIG.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Call Item Seen Shape Stock operandCost)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (multisigAnswer)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (ScriptError SpendContext)
open BtcLean.Script.Interpreter (checkMultiSig encodeBool scriptCode)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {ctx : SpendContext}
  {d fee shaFee checkFee askFee wireFee index cost : Nat} {items ks sg rest : List Item}
  {total need dummy : Item} {op : UInt8} {s t : State} {C C' : Word → Prop}
  {F : (Word → Prop) → Memory → Word → Prop}

/-- The operands of a full stack and the facts of the loop are the inputs of the
opcode, with a signature cache that `C` allows. -/
theorem visit_env (given : Given j v m) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (bare : ¬Bare v.op)
    (known : CheckGiven j.p lib j.H d fee shaFee checkFee askFee ctx j.pl.vm index v.I m C')
    (allowed : C (readLE m (j.pl.vm + 88) 8))
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0)
    (stock : Stock j.p j.H (frameArea j v) v.I (kept j v m) (entryCall j v m) m
      (total :: (ks ++ need :: (sg ++ dummy :: rest))))
    (counts : ks.length ≤ 20 ∧ sg.length ≤ ks.length) (ops : v.st.opCount + ks.length ≤ 201) :
    Env j.p (kept j v m) ((entryCall j v m).full total need dummy ks sg rest) (cursor j v) index
      j.ctx.flags j.ctx.script m C := by
  have engine := given.holds.engine
  have each : ∀ x, Seen j.p v.I x → Seen j.p (kept j v m) x := fun x s =>
    ⟨s.1, input_kept given x s.2⟩
  have base1 := visit_base given ecdsa bare
  have size := stock.few
  rw [← Call.full_length (c := entryCall j v m)] at size
  have small : rest.length < j.pl.rows := by
    have := ((entryCall j v m).full total need dummy ks sg rest).items_length
    dsimp only at size this
    omega
  have bound : j.pl.rows < 2 ^ 31 := engine.short
  have rows := given.holds.owned (j.pl.main, 24 * j.pl.rows) (List.mem_of_getElem? (i := 5) rfl)
  have clear {b : Word} {n : Nat} (own : Span v.I b n) :
      DisjointRead (StackPush.slot j.pl.main rest.length) 24 b n :=
    ((Apart.of_reads (r := (b, n)) (fun i lt => rows.apart _ (own.2 i lt) :
      DisjointRead j.pl.main (24 * j.pl.rows) b n)).mono (Handler.slot_part small bound)).reads
  exact {
    engine := base1.engine
    fixed := base1.fixed
    lax := base1.lax
    mode := base1.mode
    tap := base1.tap
    header := base1.header
    flags := engine.flags
    cache := allowed
    index := known.index.1
    scripts := engine.scripts
    place := ⟨engine.index.1, given.holds.separator.1⟩
    record := by
      rw [record_at]
      obtain ⟨one, two, three⟩ := engine.record.2
      exact ⟨engine.record.1.mono each,
        (congrArg (readLE m · 8) (BitVec.add_zero _).symm).trans one, two, three⟩
    code := ⟨engine.code.1.mono each, engine.code.2⟩
    tx := known.tx.mono each
    sized := known.sized
    rows := fun i x at_ => ⟨(stock.full at_).slot, (stock.full at_).slice⟩
    items := fun x mem => by
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
      exact (stock.full at_).item
    target := rows.write.field (24 * rest.length) 24 (by dsimp only; omega)
    outside := fun t mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ((Apart.of_reads (r := (j.pl.vm, 440)) given.holds.rows_engine).mono
          (Handler.slot_part small bound)).reads
      · exact clear (known.image.opcode (btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig)
          (by simp [texts])).2.1
      · exact clear (known.image.opcodes.barrier.mono fun _ s => s.2)
      exact clear given.frame.guard.2.2
    fits := cursor_fits given list
    small := engine.size.2.2
    counts := ⟨by rw [List.length_reverse]; exact counts.1, by
      rw [List.length_reverse, List.length_reverse]; exact counts.2⟩
    ops := by rw [List.length_reverse]; exact ops
    height := ⟨size, bound⟩ }

/-- A refusal is an error of the rule. -/
theorem visit_refused (stack : s.regs 4 = v.a.sp)
    (thread : s.regs 14 = v.g) (deep : 592 ≤ j.need)
    (e : GoEnter j.p j.H j.need 48 here btcdAMD64OpCheckMultiSig v.I s.mem s)
    (fails : ∃ err, checkMultiSig j.ctx false v.st = .error err)
    (run : Served j.p lib (Refused j.p j.H v.I (v.a.sp - word 592) (j.need - 592)
      (entryCall j v s.mem) s.mem j.fee) s) :
    Served j.p lib (fun t => Back s t ∧
      After j v s.mem (checkMultiSig j.ctx false v.st) (t.regs 0) t.mem) s := by
  obtain ⟨err, eq⟩ := fails
  rw [eq]
  obtain ⟨sp, down, -, -, close⟩ := Stage.place (L := layout) (d := j.need - 592)
    (rs := wide (entryCall j v s.mem)) e (by dsimp only; omega) (by decide)
  rw [stack] at down close
  rw [thread] at close
  subst down
  refine run.mono fun t failed => ?_
  have ⟨back, eff⟩ := close failed.stage failed.run
  exact ⟨back, .fails (counted_spent (changed_spent eff fun r one => ⟨r, one, .refl _⟩) le_rfl)
    failed.some⟩

/-- btcd's opcodeCheckMultiSig follows the Script rule for OP_CHECKMULTISIG.
The fee of the loop covers a call with any operands. A script code that
contains the running opcode is no P2WPKH program, so `Loop.not_keyHash` gives
the premise `other`. -/
theorem checkMultiSig_follows
    (needs : CheckNeeds j lib d fee shaFee checkFee askFee wireFee ctx index F) (bare : ¬Bare op)
    (other : j.ctx.sigVersion = .witnessV0 → ∀ v m, Given j v m → v.op = op →
      ¬WitnessScriptCode.KeyHash
        (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))))
    (short : ∀ n m, m ≤ n → n ≤ 20 → operandCost j.H n m ≤ j.fee)
    (price : ∀ I m (c : Call) k, j.extra I m → c.vm = j.pl.vm → c.keys.length ≤ 20 →
      c.sigs.length ≤ c.keys.length → (∀ x ∈ c.sigs, x.bytes.length ≤ 520) →
      multisigCost j.H fee (DoubleHash.cost j.H shaFee) checkFee wireFee c
        (j.ctx.script.drop k) m ≤ j.fee) :
    X86.Loop.Follows j lib btcdAMD64OpCheckMultiSigBase op (checkMultiSig j.ctx false) := by
  intro v s name entered
  have given := entered.given
  have known := needs.known _ _ given.extra
  have large := needs.known _ _ (j.steady _ (kept j v s.mem) _ s.mem given.extra fun x mem =>
    ⟨input_kept given x mem, rfl⟩)
  have code := known.image.opcode (btcdAMD64OpCheckMultiSigBase, btcdAMD64OpCheckMultiSig)
    (by simp [texts])
  obtain ⟨items, o⟩ := entered.opened code (n := 40) le_rfl
  have stack := entered.run.stack
  have thread := entered.run.thread
  have self : s.regs 6 = j.pl.vm := entered.args.2.2.2.2
  have deep := needs.deep
  have area : 592 ≤ j.need := by omega
  have top : v.a.sp - word 592 + word 592 = v.a.sp := BitVec.sub_add_cancel _ _
  have run : Runs here (v.a.sp - word 592 + word 592) v.g s := top.symm ▸ entered.run
  have stock := visit_stock given area o.stack ((Nat.le_add_right _ _).trans o.few)
  have entry := visit_entry given area stack thread o.enter o.stack
  have base1 := visit_base given needs.ecdsa (name ▸ bare)
  have linked := needs_linked (depth := j.need - 592) large.calls large.image (by omega)
  have pops := visit_pops known
  have write := given.holds.engine.write
  have small1 := given.holds.count.2
  have refuse := visit_refused (lib := lib) (v := v) stack thread area o.enter
  rcases Shape.all v.st.opCount items with bad | ⟨one, small, count, lack⟩ |
    ⟨one, small, count, bad⟩ | ⟨one, small, count, two, less, lack⟩ |
    ⟨one, small, count, two, less⟩
  · have pays := short 0 0 le_rfl (Nat.zero_le _)
    unfold operandCost at pays
    exact refuse (bad.total_error o.bytes rfl) ((entry.refuses stock base1 write
      (visit_clear given) pops code entered.canonical (by omega) small1 bad run self
      (by have := given.enough; omega)).mono fun t failed => failed.weaken (by omega))
  · exact refuse (ISA.Multisig.keys_error one small count lack o.bytes rfl)
      (entry.short_keys base1 linked stock write pops code entered.canonical (by omega) run self
        short given.enough rfl one small count lack)
  · exact refuse (ISA.Multisig.need_error one small count bad o.bytes rfl)
      (entry.short_need base1 linked stock write pops code entered.canonical (by omega) run self
        short given.enough (visit_clear given) rfl one small count bad)
  · exact refuse (ISA.Multisig.sigs_error one small count two lack o.bytes rfl)
      (entry.short_sigs base1 linked stock write pops code entered.canonical (by omega) run self
        short given.enough rfl one small count two less lack)
  -- All operands are there.
  rename_i total need dummy ks sg rest
  have env := visit_env given needs.ecdsa (name ▸ bare) known large.cache needs.list stock
    ⟨small, less⟩ count
  have cost := price _ s.mem ((entryCall j v s.mem).full total need dummy ks sg rest)
    (v.st.codeSeparator.elim 0 (·.byteAfter)) (j.steady _ (kept j v s.mem) _ s.mem given.extra
      fun x mem => ⟨input_kept given x mem, rfl⟩) rfl env.counts.1 env.counts.2
    fun x mem => (env.items x (List.mem_cons_of_mem _ (List.mem_append_left _ mem))).2.2.1
  have called := checkMultiSig_run (ctx := ctx) (visit_enter given stack thread o.enter)
    large.calls large.image (by omega) self thread (by rw [stack]) env
    (by rw [stack]; exact visit_lent given)
    (by rw [Call.full_length]; exact o.stack.1) given.holds.count.1
    (by rw [List.length_reverse]; exact one.decode) (by rw [List.length_reverse]; exact two.decode)
    ⟨known.body, known.index.2⟩ (fun kind => ⟨needs.segwit (by simpa using kind) _ _
      (j.steady _ (kept j v s.mem) _ s.mem given.extra fun x mem => ⟨input_kept given x mem, rfl⟩),
      other (by simpa using kind) v _ given name⟩) given.parses (needs.cached _ given.enough)
    (cost.trans given.enough)
  have code : scriptCode j.ctx v.st =
      j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)) := by
    unfold scriptCode
    cases v.st.codeSeparator <;> rfl
  have rule := Spend.checkMultiSig_answer j.ctx v.st (ctx := ctx) (total := total.bytes)
    (required := need.bytes) (dummy := dummy.bytes) (rest := rest.map Item.bytes)
    (sigs := sg.reverse.map Item.bytes) (keys := ks.reverse.map Item.bytes) needs.checker
    needs.ecdsa
    (by rw [o.bytes]; simp) (by simpa [ISA.Multisig.Reads] using one)
    (by simpa [ISA.Multisig.Reads] using two)
    (by simpa using less) (by simpa using small) (by simpa using count)
  rw [code] at rule
  rw [rule]
  rw [Call.full_version, entry_version needs.ecdsa] at called
  refine called.mono fun t ⟨back, done, eff⟩ => ⟨back, ?_⟩
  generalize multisigAnswer j.ctx.flags ctx j.ctx.sigVersion
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) dummy.bytes
    (sg.reverse.map Item.bytes) (ks.reverse.map Item.bytes) = answer at done ⊢
  rw [stack] at eff
  have size := o.few
  simp only [List.length_cons, List.length_append] at size
  cases answer with
  | error err =>
    refine .fails (counted_spent (changed_spent eff fun r one => ?_) cost) done
    simp only [written, gaps, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact ⟨_, .tail _ (.tail _ (.head _)), 24 * rest.length, rfl, by dsimp only; omega⟩
    · exact ⟨_, .head _, .refl _⟩
    exact ⟨_, .tail _ (.head _), .refl _⟩
  | ok bit =>
    obtain ⟨nil, -, depth, counted, pushed⟩ := done
    have after := pushed_after (front := total :: (ks ++ need :: (sg ++ [dummy])))
      (ops := v.st.opCount + ks.length) given (by simpa using o.stack) (by omega) nil depth
      (by rw [counted, List.length_reverse]) count pushed (eff.mono fun r one => by
        refine ⟨r, ?_, .refl r⟩
        simp only [written, gaps, changed, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at one ⊢
        clear * - one
        tauto) cost
    simpa [Except.map] using after

/-- The dispatcher of the loop may call opcodeCheckMultiSig for
OP_CHECKMULTISIG. -/
theorem checkMultiSig_runs (follows : X86.Loop.Follows j lib btcdAMD64OpCheckMultiSigBase 174
    (checkMultiSig j.ctx false)) : Handles j lib btcdAMD64OpCheckMultiSigBase opcodeArgs 174 :=
  follows.runs (kind := .checkMultiSig false) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.Multisig
