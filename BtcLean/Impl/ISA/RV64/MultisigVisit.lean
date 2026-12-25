import BtcLean.Impl.ISA.LoopAnswered
import BtcLean.Impl.ISA.RV64.CheckGiven
import BtcLean.Impl.ISA.RV64.CheckVerify
import BtcLean.Impl.ISA.RV64.MultisigShort
import BtcLean.Impl.ISA.RV64.NumberNip

/-!
  # The facts of the script loop at the entry of btcd's RV64 opcodeCheckMultiSig

  The loop describes the memory by the state of the Script rule. The proof of
  the opcode needs a list of inputs that stay the same. This module takes all
  bytes that the opcode may not change as inputs.

  Checked claims:
  * The facts of the loop give the premises of the opcode that do not depend on
    its operands.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Call Item Seen Stock)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {j : Job} {v : Visit} {m : Memory} {lib : Library} {S V E : Service} {ctx : SpendContext}
  {index e : Nat} {link : Word} {items : List Item}

/-- The bytes that the opcode may not change. -/
abbrev kept (j : Job) (v : Visit) (m : Memory) : Word → Prop :=
  Spared j.H v.a (counters j.pl.vm) m

/-- The frame of the opcode with the stack below it. -/
abbrev frameArea (v : Visit) : StackArea := ⟨v.a.sp - word 600, v.a.depth - 600, 648⟩

/-- The call without its operands. -/
abbrev entryCall (j : Job) (v : Visit) (m : Memory) (link : Word) : Call :=
  ⟨v.g, link, readLE m v.a.sp 8, j.pl.vm, j.pl.main, 0, v.st.opCount, blank, [], blank, [], blank⟩

/-- The current script and the last executed OP_CODESEPARATOR. -/
abbrev cursor (j : Job) (v : Visit) : SigParse.Cursor :=
  ⟨j.pl.table, j.pl.count, j.pl.index, j.pl.text, j.pl.cap,
    v.st.codeSeparator.elim 0 (·.byteAfter)⟩

/-- No input of the loop lies in the two counters. -/
theorem input_out (given : Given j v m) : ∀ x, v.I x → Outside (counters j.pl.vm) x := by
  intro x mem r one
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    (given.holds.owned r (List.mem_of_getElem? eq)).apart x mem
  simp only [counters, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact own 1 (r := (j.pl.vm + 296, 8)) rfl
  exact own 4 (r := (j.pl.vm + 376, 8)) rfl

/-- The inputs of the loop stay the same. -/
theorem input_kept (given : Given j v m) : ∀ x, v.I x → kept j v m x :=
  spared_input given.frame (input_out given)

/-- The frame of the opcode is free, and the kept bytes have their values. -/
theorem visit_frame (given : Given j v m) (deep : 600 ≤ v.a.depth) :
    GoFrame j.p j.H (frameArea v) v.g (kept j v m) m m :=
  (spared_frame given.frame (input_out given)).callee (k := 600) (d := v.a.depth - 600)
    (top := 648) (by omega) (by have := given.area.2; omega) rfl

/-- The items of the loop are the operands. -/
theorem visit_stock (given : Given j v m) (deep : 600 ≤ v.a.depth)
    (loaded : Handler.Items (Handler.ground j v m) items m) (few : items.length ≤ 1000) :
    Stock j.p j.H (frameArea v) v.I (kept j v m) (entryCall j v m link) m items where
  stage := given.stage.callee (k := 600) (d := v.a.depth - 600) (top := 648) (by omega)
    (by have := given.area.2; omega) rfl
  loaded := loaded
  few := few
  wide := input_kept given
  rows := by simpa [word] using (given.holds.rows_spared).field 0 (24 * 1000) (by decide)

/-- The engine and the code. -/
theorem visit_base (given : Given j v m) (base : j.ctx.sigVersion = .base)
    (known : CheckGiven j.p S V E ctx j.pl.vm index v.I m) :
    Base j.p (kept j v m) (entryCall j v m link) m where
  engine := ⟨given.holds.engine.read, given.holds.engine.write, given.holds.engine.lined.1⟩
  even := given.holds.engine.lined.2.1
  fixed := by
    refine ⟨?_, given.holds.engine_spared (off := 304) (n := 72) given.frame (by decide)
      (by decide), given.holds.engine_spared (off := 384) (n := 56) given.frame (by decide)
      (by decide)⟩
    simpa [word] using given.holds.engine_spared (off := 0) (n := 296) given.frame (by decide)
      (by decide)
  gap := fun x mem => mem.2.2
  lax := given.holds.engine.lax.1
  tap := by
    have mode := given.mode
    rw [base] at mode
    exact given.holds.engine.tap.trans mode.1
  header := given.holds.engine.main
  barrier := ⟨known.barrier.1.mono fun x s => ⟨s.1, input_kept given x s.2⟩, known.barrier.2⟩
  data := fun t mem => by
    obtain ⟨read, span, image⟩ := known.datas t (.tail _ mem)
    exact ⟨read, span.mono (input_kept given), image⟩
  text := fun t mem => by
    obtain ⟨run, span, image⟩ := known.texts t (List.mem_append_left _ mem)
    exact ⟨run, span.mono (input_kept given), image⟩

/-- The slice record of the current script. -/
theorem record_at : (cursor j v).record = j.pl.table + word (24 * j.pl.index) := by
  rw [SigParse.Cursor.record, word, word, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

/-- The limits that do not depend on the operands. -/
theorem visit_limits (given : Given j v m) (even : link &&& ~~~1 = link)
    (deep : 1024 + S.depth + V.depth ≤ j.need ∧ 600 + e ≤ j.need) (hash : 296 ≤ S.depth)
    (list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0) :
    Frame j.H S V e (frameArea v) (entryCall j v m link) (cursor j v) j.ctx.script where
  even := even
  engine := (given.holds.engine_off given.frame).mono fun x away =>
    given.frame.held.off_callee (k := 600) (d := v.a.depth - 600) (n := 648) away
      (by have := given.area.1; omega) (by have := given.area.2; omega)
  free := fun x mine r one => by
    by_contra! inside
    have own (i : Nat) {r : Word × Nat}
        (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
      (given.holds.owned r (List.mem_of_getElem? eq)).safe
    have bad : ∀ {r : Word × Nat}, Span (j.H.Safe v.a.sp m) r.1 r.2 →
        (x - r.1).toNat < r.2 → False := fun safe inside => by
      have := (safe.2 _ inside).user
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact this mine
    simp only [gaps, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact bad (own 1 (r := (j.pl.vm + 296, 8)) rfl) inside
    exact bad (own 4 (r := (j.pl.vm + 376, 8)) rfl) inside
  deep := by have := given.area.1; dsimp only; omega
  hash := hash
  fits := {
    inside := ⟨given.holds.engine.index.2, list.1⟩
    aligned := by rw [record_at]; exact list.2
    room := ⟨given.holds.engine.size.1, given.holds.engine.size.2.1⟩
    cut := given.holds.separator.2 }
  small := given.holds.engine.size.2.2
  counts := ⟨Nat.zero_le _, le_rfl⟩
  ops := given.holds.count.2
  height := (by decide : 3 ≤ 1000)

/-- The opcode has not done anything yet. -/
theorem visit_entry (given : Given j v m) (deep : 600 ≤ v.a.depth)
    (loaded : Handler.Items (Handler.ground j v m) items m) :
    Paused j.p j.H (kept j v m) (v.a.sp - word 600) (v.a.depth - 600) (entryCall j v m link) m
      items.length v.st.opCount 0 [(600, readLE m v.a.sp 8)] m where
  frame := visit_frame given deep
  words := fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    dsimp only
    rw [BitVec.sub_add_cancel]
  items := loaded.1
  count := given.holds.count.1
  grown := .refl
  engine := (given.holds.engine_safe given.frame).mono fun x safe =>
    given.frame.held.safe safe deep

/-- The code of the callees that pop items. -/
theorem visit_pops (given : Given j v m)
    (known : CheckGiven j.p S V E ctx j.pl.vm index v.I m) (boxes : Boxes j.p lib j.H) :
    PopCode ((entryCall j v m link).ground j.p j.H v.I m) lib := by
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ texts) : Linked j.p v.I m t :=
    known.texts t (List.mem_append_left _ mem)
  have box : BoxCode ((entryCall j v m link).ground j.p j.H v.I m) lib :=
    ⟨text (by simp [texts, SigParse.texts]), text (by simp [texts, SigParse.texts]),
      known.datas _ (.tail _ (List.mem_append_left _
        (List.mem_append_right _ (.head _)))), boxes⟩
  have nip : Linked j.p v.I m (btcdRV64NipNBase, btcdRV64NipN) := text (by simp [texts])
  exact ⟨text (by simp [texts]), nip, text (by simp [texts]), box,
    nip_fails nip box given.holds.engine.write⟩

end BtcLean.Impl.ISA.RV64.Multisig
