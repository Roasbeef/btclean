import BtcLean.Impl.ISA.Spend.CopiedTx
import BtcLean.Impl.ISA.X86.CloneFinish
import BtcLean.Impl.ISA.X86.CloneLoops
import BtcLean.Impl.ISA.X86.CloneTables

/-!
  # The copied inputs of shallowCopyTx on x86-64

  Checked claims:
  * The first loop fills the array of input records. The routine then
    allocates the array of output records and starts the second loop.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (CopyBlocks TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count Spans)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx a ins outs : Word}
  {depth d n cost : Nat} {I : Word → Prop} {start mem m : Memory} {version time : BitVec 32}
  {s : State}

/-- The array of input records is filled, and that of the output records is
allocated. -/
theorem copyInputs (needs : Needs p lib H d I start) (deep : 8 + d ≤ depth)
    (h : Kept p H layout sp g depth I start mem
      ((32, 8, word (count mem (tx + 8))) :: header ins outs (count mem (tx + 8))
        (count mem (tx + 32)) version time ++ args link tx) cost s.mem)
    (run : Runs (here + 266) sp g s)
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ mem) mem tx)
    (objects : GoObjects p H ⟨sp, depth, layout.top⟩ I [(ins, 8 * count mem (tx + 8)),
      (outs, 8 * count mem (tx + 32)), (s.regs 0, 96 * count mem (tx + 8))] mem s.mem)
    (room : cost + H.charge (32 * count mem (tx + 32)) ≤ H.room mem) :
    Served p lib (fun t => ∃ b : CopyBlocks, b.ins = ins ∧ b.outs = outs ∧ t.regs 0 = b.outRow ∧
      Runs (here + 640) sp g t ∧ t.regs 1 = 0 ∧ t.regs 2 = word (count mem (tx + 32)) ∧
      t.regs 6 = readLE mem (tx + 32) 8 ∧ t.regs 7 = word (count mem (tx + 32)) ∧
      Kept p H layout sp g depth I start mem (header ins outs (count mem (tx + 8))
        (count mem (tx + 32)) version time ++ args link tx)
        (cost + H.charge (32 * count mem (tx + 32))) t.mem ∧
      GoObjects p H ⟨sp, depth, layout.top⟩ I (b.ranges (count mem (tx + 8))
        (count mem (tx + 32))) mem t.mem ∧
      (b.inputs mem tx).Copied mem t.mem) s := by
  have head := Reads.source spans.header
  have numIn : readLE mem (tx + 16) 8 = word (count mem (tx + 8)) := by
    rw [← count_word, BitVec.add_assoc]
    rfl
  have numOut : readLE mem (tx + 40) 8 = word (count mem (tx + 32)) := by
    rw [← count_word, BitVec.add_assoc]
    rfl
  have few := spans.outs.1
  have few' := spans.ins.1
  refine .block (enterInputs h.rebase needs.code needs.user run rfl (h.source head)
    ((h.load head 16 8 (by decide)).trans numIn)) fun t ⟨run, r0, r1, r2, r6, r7, r8, k⟩ => ?_
  replace r6 := r6.trans (h.load head 8 8 (by decide))
  have objects := objects.after k.effect.grown
  have k := h.join k
  simp only [Nat.add_zero] at k
  let c : TableCopy := ⟨s.regs 0, ins, 96, count mem (tx + 8), Spend.TxRead.entry mem (tx + 8)⟩
  have start_ : Copying p H layout sp g depth I start mem t.mem _ cost c 0 t.mem := {
    kept := k
    rows := objects.owned (s.regs 0, 96 * count mem (tx + 8)) (by simp)
    table := objects.owned (ins, 8 * count mem (tx + 8)) (by simp)
    rowsFree := objects.free (s.regs 0, 96 * count mem (tx + 8)) (by simp)
    tableFree := objects.free (ins, 8 * count mem (tx + 8)) (by simp)
    gap := ((List.pairwise_cons.mp objects.apart).1 (s.regs 0, 96 * count mem (tx + 8))
      (by simp)).flip
    src := fun q lt => Reads.source (spans.input q lt)
    done := .start }
  refine (inputs (c := c) (from_ := readLE mem (tx + 8) 8) (tx := tx) needs.code needs.user
    needs.flag (by omega) rfl (show count mem (tx + 8) < 2 ^ 62 by omega)
    ⟨Reads.source spans.ins, fun _ _ => rfl⟩ (by field_mem) (by field_mem)
    ⟨run, r0, r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r6,
      List.forall_mem_cons.mpr ⟨r7, List.forall_mem_singleton.mpr r8⟩⟩⟩, start_⟩).bind
    fun u at_ => ?_
  obtain ⟨run, -, cursor, regs, copying⟩ := at_
  have copied := copying.copied k
  have objects := objects.after
    (objects.wrote copying.done.writes (by simp [TableCopy.writes, c]))
  have whole := copying.kept
  have source (r : Word × Nat) (mem : r ∈ _) := Source.owned (objects.owned r mem)
  have grown := whole.effect.grown.room
  refine Served.block (fourth whole.rebase needs.code needs.user (by omega) run cursor
    (regs (7, word c.size) (by simp)) (regs (2, tx) (by simp)) (whole.source head)
    ((whole.load head 40 8 (by decide)).trans numOut)) fun v ⟨q, k, at_, kind, len, cap⟩ => ?_
  refine Kept.slice (k := .output) needs.slices k at_ needs.make deep
    (canonical (k := 598) (by decide)) (needs.types _ (by simp)) kind len cap le_rfl (by omega)
    (by change 0 + H.charge (32 * _) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun w run k4 own4 fresh4 => ?_
  change Kept p H layout sp g depth I start u.mem _ (0 + H.charge (32 * _)) _ at k4
  change GoOwned p H _ I _ (32 * _) _ at own4
  have objects := objects.add whole.effect.grown k4.effect.grown own4 fresh4.free
  have k5 := whole.join k4
  refine Served.block (enterOutputs k5.rebase needs.code needs.user run rfl (k5.source head)
    ((k5.load head 40 8 (by decide)).trans numOut)) fun x ⟨run, r0, r1, r2, r6, r7, k⟩ => ?_
  replace r6 := r6.trans (k5.load head 32 8 (by decide))
  have last := k4.join k
  exact .done ⟨⟨ins, outs, s.regs 0, w.regs 0⟩, rfl, rfl, r0, run, r1, r2, r6, r7,
    (k5.join k).weaken (by omega), objects.after k.effect.grown,
    copied.after (last.same (source (s.regs 0, 96 * count mem (tx + 8)) (by simp)))
      (last.same (source (ins, 8 * count mem (tx + 8)) (by simp)))⟩

end BtcLean.Impl.ISA.X86.Clone
