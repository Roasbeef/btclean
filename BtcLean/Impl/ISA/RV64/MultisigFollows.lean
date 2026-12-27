import BtcLean.Impl.ISA.LoopScriptCode
import BtcLean.Impl.ISA.MultisigFull
import BtcLean.Impl.ISA.RV64.CheckNeeds
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.MultisigRun
import BtcLean.Impl.ISA.RV64.MultisigVisit
import BtcLean.Impl.ISA.Spend.MultisigAnswer

/-!
  # btcd's RV64 opcodeCheckMultiSig in the script loop

  The loop calls the function with any stack and any state of a legacy script
  or of a version-zero witness script. This joins the run with all operands and
  the refusals into one statement about the Script rule. It covers bare multisig
  scripts, P2SH and P2WSH.

  Checked claims:
  * The function does what the Script rule for OP_CHECKMULTISIG says, for every
    stack. It returns an error if and only if the rule fails.
  * The dispatcher of the loop may call it for OP_CHECKMULTISIG.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Call Item Operand Seen Shape Signs Stock operandCost)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.Spend (multisigAnswer)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError SpendContext)
open BtcLean.Script.Interpreter (checkMultiSig encodeBool scriptCode)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {S V E : Service} {ctx : SpendContext}
  {index e fee cost : Nat} {link : Word} {items ks sg rest : List Item} {total need dummy : Item}
  {op : UInt8} {t : State} {bit : Bool}

/-- The call with all its operands. The lists have the top item first. -/
abbrev fullCall (j : Job) (v : Visit) (m : Memory) (link : Word) (total need dummy : Item)
    (ks sg rest : List Item) : Call :=
  (entryCall j v m link).full total need dummy ks sg rest

/-- The cells that the opcode changes. -/
def written (pl : Place) : List (Word × Nat) :=
  [(pl.vm + 296, 8), (pl.vm + 376, 8), (pl.main, 24 * pl.rows)]

/-- After an error the loop only needs the bound on the changes. -/
theorem Failed.after {c : Call} {err : ScriptError} (given : Given j v m)
    (thread : c.outer = readLE m v.a.sp 8)
    (h : Failed j.p j.H (kept j v m) (v.a.sp - word 600) (v.a.depth - 600) c m cost t)
    (le : cost ≤ j.fee) : After j v m (.error err) (t.regs 10) t.mem := by
  have link := h.outer
  rw [show v.a.sp - word 600 + 600 = v.a.sp from BitVec.sub_add_cancel _ _, thread] at link
  have spent := spared_spent given.frame.held given.area.2 h.frame.same link h.grown
  exact .fails (counted_spent (spent.wider (fun r one => by
    simp only [counters, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
    tauto) le_rfl) le) h.some

/-- After a success the memory holds the new state. -/
theorem Pushed.after (given : Given j v m)
    (stock : Stock j.p j.H (frameArea v) v.I (kept j v m) (entryCall j v m link) m
      (total :: (ks ++ need :: (sg ++ dummy :: rest))))
    (few : v.st.opCount + ks.length ≤ 201)
    (h : Pushed j.p j.H (kept j v m) (v.a.sp - word 600) (v.a.depth - 600)
      (fullCall j v m link total need dummy ks sg rest) m bit cost t) (le : cost ≤ j.fee) :
    After j v m (.ok { v.st with
      stack := encodeBool bit :: rest.map Item.bytes, opCount := v.st.opCount + ks.length })
      (t.regs 10) t.mem := by
  obtain ⟨pc, stack, thread, outer, nil, heap, ptr, paused, mem, value⟩ := h
  dsimp only at outer mem value
  have stock1 : Stock j.p j.H (frameArea v) v.I (kept j v m)
      (fullCall j v m link total need dummy ks sg rest) m
      ((fullCall j v m link total need dummy ks sg rest).items.reverse ++ rest) := by
    rw [Call.full_items]
    exact ⟨stock.stage, stock.loaded, stock.few, stock.wide, stock.rows⟩
  have small : rest.length < j.pl.rows := by
    have := stock1.few
    rw [List.length_append, List.length_reverse, Call.items_length] at this
    change _ + _ ≤ j.pl.rows at this
    omega
  have stage := stock1.now paused.frame paused.grown
  have loaded := stock1.below paused.frame paused.items
  obtain ⟨J, x, fresh, eq, seen⟩ := bool_item (I := v.I) value
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    given.holds.owned r (List.mem_of_getElem? eq)
  have off : ∀ y, J y → Outside [(j.pl.vm + 296, 8), (j.pl.main, 24 * j.pl.rows)] y := by
    intro y new r one
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact (own 1 (r := (j.pl.vm + 296, 8)) rfl).clear (fresh y new).2
    exact (own 5 (r := (j.pl.main, 24 * j.pl.rows)) rfl).clear (fresh y new).2
  obtain ⟨spent, stacked⟩ := stage.push (slots := 0) (n := 0) loaded small seen off
  have writes := Handler.write_changes (vm := j.pl.vm) (main := j.pl.main) (m := heap) (ptr := ptr)
    (len := word bit.toNat) (cap := word bit.toNat) small given.holds.engine.short
  have size : (encodeBool bit).length = bit.toNat := by cases bit <;> rfl
  subst eq
  dsimp only at spent stacked
  rw [size, ← mem] at spent stacked
  rw [← mem] at writes
  have link1 := outer
  rw [show v.a.sp - word 600 + 600 = v.a.sp from BitVec.sub_add_cancel _ _] at link1
  have grown : j.H.Grown cost m t.mem := paused.grown.trans spent.grown
  have whole := spared_spent (rs := written j.pl) given.frame.held given.area.2
    (fun y mem => (writes y fun r one => mem.2.2 r (by
      simp only [written, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
      tauto)).trans (paused.frame.same y ⟨mem.1, mem.2.1, fun r one => mem.2.2 r (by
      simp only [counters, written, List.mem_cons, List.not_mem_nil, or_false] at one ⊢
      tauto)⟩)) link1 grown
  have count : readLE t.mem (j.pl.vm + 376) 8 = word (v.st.opCount + ks.length) := by
    refine (writes.read fun r one => ?_).trans (paused.count.trans (by rw [List.length_reverse]))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact Segwit.gap_disjoint (b := 296) (k := 8) (by decide) (by decide) (by decide)
    exact (given.holds.cell_apart (i := 4) (k := 5) (by simp [cells, openWords])
      (by simp [cells, openWords]) (by decide)).reads.flip
  exact given.counted whole le nil.1
    (fun y new => ⟨spent.grown.live y (fresh y new).1, (fresh y new).2⟩) stacked count few

/-- The operands of a full stack and the facts of the loop are the inputs of the
opcode. -/
theorem visit_env (given : Given j v m) (ecdsa : j.ctx.sigVersion ≠ .tapscript)
    (bare : ¬Bare v.op)
    (known : CheckGiven j.p S V E ctx j.pl.vm index v.I m)
    (stock : Stock j.p j.H (frameArea v) v.I (kept j v m) (entryCall j v m link) m
      (total :: (ks ++ need :: (sg ++ dummy :: rest)))) :
    Env j.p S V (kept j v m) (fullCall j v m link total need dummy ks sg rest) (cursor j v) index
      j.ctx.flags j.ctx.script m := by
  have engine := given.holds.engine
  have wide := input_kept given
  have each : ∀ x, Seen j.p v.I x → Seen j.p (kept j v m) x := fun x s => ⟨s.1, wide x s.2⟩
  have base1 := visit_base (link := link) given ecdsa known
  have small : rest.length < j.pl.rows := by
    have := stock.few
    simp only [List.length_cons, List.length_append] at this
    omega
  have rows := given.holds.owned (j.pl.main, 24 * j.pl.rows) (List.mem_of_getElem? (i := 5) rfl)
  have clear {b : Word} {n : Nat} (own : Span v.I b n) :
      DisjointRead (StackPush.slot j.pl.main rest.length) 24 b n :=
    ((Apart.of_reads (r := (b, n)) (fun i lt => rows.apart _ (own.2 i lt) :
      DisjointRead j.pl.main (24 * j.pl.rows) b n)).mono
      (Handler.slot_part small given.holds.engine.short)).reads
  have operand : ∀ i x, (fullCall j v m link total need dummy ks sg rest).items[i]? = some x →
      Operand j.p (kept j v m) j.pl.main m (rest.length + i) x := fun _ _ at_ => stock.full at_
  exact {
    engine := base1.engine
    even := base1.even
    fixed := base1.fixed
    gap := base1.gap
    lax := base1.lax
    tap := base1.tap
    header := base1.header
    barrier := base1.barrier
    data := base1.data
    text := base1.text
    flags := engine.flags
    mode := visit_mode (link := link) given ecdsa bare
    cache := known.cache.now (fun x s => wide x s.2) fun _ _ => rfl
    index := known.index.1
    scripts := engine.scripts
    place := ⟨engine.index.1, given.holds.separator.1⟩
    record := by
      rw [record_at]
      obtain ⟨one, two, three⟩ := engine.record.2
      exact ⟨engine.record.1.mono each,
        (congrArg (readLE m · 8) (BitVec.add_zero _).symm).trans one, two, three⟩
    code := ⟨engine.code.1.mono each, engine.code.2⟩
    tx := Legacy.spans_mono each known.tx
    lined := known.lined
    sized := known.sized
    slot := known.slot.mono each
    records := known.records.mono each
    hits := known.hits.mono each
    tables := known.tables
    scalar := ⟨each _ known.scalar.1, known.scalar.2⟩
    clear := ⟨known.apart, clear (known.barrier.1.mono fun _ s => s.2)⟩
    outside := clear (known.texts _ (List.mem_append_left _ (.head _))).2.1
    images := ⟨fun x mem => ⟨each x (known.images S (by simp) x mem).1,
        (known.images S (by simp) x mem).2⟩,
      fun x mem => ⟨each x (known.images V (by simp) x mem).1,
        (known.images V (by simp) x mem).2⟩⟩
    rows := fun i x at_ => ⟨(operand i x at_).slot, (operand i x at_).slice⟩
    items := fun x mem => by
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
      exact (operand i x at_).item
    target := rows.write.field (24 * rest.length) 24 (by dsimp only; omega) }

/-- btcd's opcodeCheckMultiSig follows the Script rule for OP_CHECKMULTISIG.
The fee of the loop covers a call with any operands. A script code that
contains the running opcode is no P2WPKH program, so `Loop.not_keyHash` gives
the premise `other`. -/
theorem checkMultiSig_follows (needs : CheckNeeds j lib S V E ctx index e fee) (bare : ¬Bare op)
    (other : j.ctx.sigVersion = .witnessV0 → ∀ v m, Given j v m → v.op = op →
      ¬WitnessScriptCode.KeyHash
        (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))))
    (short : ∀ n m, m ≤ n → n ≤ 20 → operandCost j.H n m ≤ j.fee)
    (price : ∀ I m (c : Call) k, j.extra I m → c.vm = j.pl.vm → c.keys.length ≤ 20 →
      c.sigs.length ≤ c.keys.length → (∀ x ∈ c.sigs, x.bytes.length ≤ 520) →
      multisigCost j.H S V fee c (j.ctx.script.drop k) m ≤ j.fee) :
    Follows j lib btcdRV64OpCheckMultiSigBase op (checkMultiSig j.ctx false) := by
  obtain ⟨ecdsa, checker, known, list, deep, hash, calls, covers, segwit, -⟩ := needs
  rintro v ⟨_, r, m⟩ name ⟨rfl, even, stack, thread, ⟨-, -, -, -, self⟩, given⟩
  dsimp only at even stack thread self given ⊢
  obtain ⟨items, eq, loaded, few⟩ := given.items
  replace few := Nat.le_of_add_right_le few
  have known1 := known _ _ given.extra
  have area : 600 ≤ v.a.depth := by have := given.area.1; omega
  have top : v.a.sp - word 600 + 600 = v.a.sp := BitVec.sub_add_cancel _ _
  have sp1 : r 2 = v.a.sp - word 600 + 600 := stack.trans top.symm
  have stock := visit_stock (link := r 1) given area loaded few
  have entry := visit_entry (link := r 1) given area loaded
  have base1 := visit_base (link := r 1) given ecdsa known1
  have limits := visit_limits (S := S) (V := V) (e := e) given even (by omega) hash list
  have pops := visit_pops (link := r 1) given known1 calls.boxes
  have enough := given.enough
  -- A refusal is an error of the rule.
  have refuse (fails : ∃ err, checkMultiSig j.ctx false v.st = .error err)
      (run : Served j.p lib (Failed j.p j.H (kept j v m) (v.a.sp - word 600) (v.a.depth - 600)
        (entryCall j v m (r 1)) m j.fee) ⟨btcdRV64OpCheckMultiSigBase, r, m⟩) :
      Served j.p lib (fun t => Back ⟨btcdRV64OpCheckMultiSigBase, r, m⟩ t ∧
        After j v m (checkMultiSig j.ctx false v.st) (t.regs 10) t.mem)
        ⟨btcdRV64OpCheckMultiSigBase, r, m⟩ := by
    obtain ⟨err, eq⟩ := fails
    rw [eq]
    exact run.mono fun t failed => ⟨⟨failed.pc, failed.stack.trans sp1.symm,
      failed.thread.trans thread.symm⟩, failed.after given rfl le_rfl⟩
  rcases Shape.all v.st.opCount items with bad | ⟨one, small, count, lack⟩ |
    ⟨one, small, count, bad⟩ | ⟨one, small, count, two, less, lack⟩ |
    ⟨one, small, count, two, less⟩
  · have pays := short 0 0 le_rfl (Nat.zero_le _)
    unfold operandCost at pays
    exact refuse (bad.total_error eq rfl) ((entry.refuses base1 limits stock pops calls.boxes bad
      rfl rfl sp1 thread self (by omega)).mono fun t failed => failed.raise (by omega))
  · exact refuse (Multisig.keys_error one small count lack eq rfl)
      (entry.short_keys base1 limits stock pops calls.tables rfl rfl sp1 thread self short enough
        rfl one small count lack)
  · exact refuse (Multisig.need_error one small count bad eq rfl)
      (entry.short_need base1 limits stock pops calls.boxes calls.tables rfl rfl sp1 thread self
        short enough rfl one small count bad)
  · exact refuse (Multisig.sigs_error one small count two lack eq rfl)
      (entry.short_sigs base1 limits stock pops calls.tables rfl rfl sp1 thread self short enough
        calls.digest rfl one small count two less lack)
  -- All operands are there.
  rename_i total need dummy ks sg rest
  have size := stock.few
  simp only [List.length_cons, List.length_append] at size
  have env := visit_env (link := r 1) given ecdsa (name ▸ bare) known1 stock
  have frame : Frame j.H S V e (frameArea v) (fullCall j v m (r 1) total need dummy ks sg rest)
      (cursor j v) j.ctx.script := { limits with
    counts := ⟨by rw [List.length_reverse]; exact small, by
      rw [List.length_reverse, List.length_reverse]; exact less⟩
    ops := by rw [List.length_reverse]; exact count
    height := by
      have wide := given.holds.engine.wide
      rw [Call.items_length, List.length_reverse, List.length_reverse]
      change rest.length + (sg.length + ks.length + 3) ≤ j.pl.rows ∧
        1003 ≤ j.pl.rows ∧ j.pl.rows < 2 ^ 31
      change _ ≤ j.pl.rows at size
      omega }
  have cost := price _ m (fullCall j v m (r 1) total need dummy ks sg rest)
    (v.st.codeSeparator.elim 0 (·.byteAfter)) given.extra rfl frame.counts.1 frame.counts.2
    fun x mem => (env.items x (List.mem_cons_of_mem _ (List.mem_append_left _ mem))).2.2.1
  have entry1 : Paused j.p j.H (kept j v m) (v.a.sp - word 600) (v.a.depth - 600)
      (fullCall j v m (r 1) total need dummy ks sg rest) m
      ((fullCall j v m (r 1) total need dummy ks sg rest).below +
        (fullCall j v m (r 1) total need dummy ks sg rest).items.length) v.st.opCount 0
      [(600, readLE m v.a.sp 8)] m := by
    rw [Call.full_length]
    exact ⟨entry.frame, entry.words, entry.items, entry.count, entry.grown, entry.engine⟩
  have witness : (fullCall j v m (r 1) total need dummy ks sg rest).witness = true →
      (∃ d, 576 + d ≤ v.a.depth - 600 ∧
        SegwitGiven j.p lib j.H d fee (kept j v m) ctx j.pl.vm m) ∧
      ¬WitnessScriptCode.KeyHash (j.ctx.script.drop (cursor j v).sep) := fun kind => by
    have version : j.ctx.sigVersion = .witnessV0 := by simpa using kind
    have := given.area.1
    exact ⟨⟨e, by omega, segwit version _ _ (j.steady _ (kept j v m) _ m given.extra fun x mem =>
      ⟨input_kept given x mem, rfl⟩)⟩, other version v _ given name⟩
  have run := checkMultiSig_run (s := ⟨btcdRV64OpCheckMultiSigBase, r, m⟩) (ctx := ctx) entry1 env
    frame rfl rfl sp1 thread self (by rw [List.length_reverse]; exact one.decode)
    (by rw [List.length_reverse]; exact two.decode)
    ⟨known1.body, known1.index.2⟩ witness given.parses (cost.trans enough) calls covers
  have code : scriptCode j.ctx v.st =
      j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)) := by
    unfold scriptCode
    cases v.st.codeSeparator <;> rfl
  have rule := Spend.checkMultiSig_answer j.ctx v.st (ctx := ctx) (total := total.bytes)
    (required := need.bytes) (dummy := dummy.bytes) (rest := rest.map Item.bytes)
    (sigs := sg.reverse.map Item.bytes) (keys := ks.reverse.map Item.bytes) checker
    ecdsa (by rw [eq]; simp) (by simpa [ISA.Multisig.Reads] using one)
    (by simpa [ISA.Multisig.Reads] using two)
    (by simpa using less) (by simpa using small) (by simpa using count)
  rw [code] at rule
  rw [rule]
  rw [Call.full_version, entry_version ecdsa] at run
  refine run.mono fun t done => ?_
  generalize multisigAnswer j.ctx.flags ctx j.ctx.sigVersion
    (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) dummy.bytes
    (sg.reverse.map Item.bytes) (ks.reverse.map Item.bytes) = answer at done ⊢
  cases answer with
  | error err =>
    have failed : Failed _ _ _ _ _ _ _ _ _ := done
    exact ⟨⟨failed.pc, failed.stack.trans sp1.symm, failed.thread.trans thread.symm⟩,
      failed.after given rfl cost⟩
  | ok bit =>
    have pushed : Pushed _ _ _ _ _ _ _ _ _ _ := done
    refine ⟨⟨pushed.pc, pushed.stack.trans sp1.symm, pushed.thread.trans thread.symm⟩, ?_⟩
    have after := pushed.after given stock count cost
    simpa [Except.map] using after

/-- The dispatcher of the loop may call opcodeCheckMultiSig for
OP_CHECKMULTISIG. -/
theorem checkMultiSig_runs (follows : Follows j lib btcdRV64OpCheckMultiSigBase 174
    (checkMultiSig j.ctx false)) : Runs j lib btcdRV64OpCheckMultiSigBase opcodeArgs 174 :=
  follows.runs (kind := .checkMultiSig false) (by decide) rfl fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Multisig
