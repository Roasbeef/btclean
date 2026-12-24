import BtcLean.Impl.ISA.X86.CloneInputs
import BtcLean.Impl.ISA.X86.CloneReply

/-!
  # Every run of shallowCopyTx on x86-64

  btcd copies a transaction before it edits it for the legacy signature hash.
  The proof covers any transaction, any addresses and any contents of the
  heap.

  Checked claims:
  * Every run from the entry returns a copy of all input and output records,
    in four new blocks.
  * The routine changes only its frame, the argument slot and new blocks.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (CopyBlocks TableCopy)
open BtcLean.Impl.ISA.Spend.TxRead (count Spans)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx : Word}
  {depth d cost : Nat} {I : Word → Prop} {start mem m : Memory} {version time : BitVec 32}
  {s : State} {b : CopyBlocks}

/-- What the four allocations take from the heap. -/
def charge (H : GoHeap) (m : Memory) (tx : Word) : Nat :=
  H.charge (8 * count m (tx + 8)) + H.charge (8 * count m (tx + 32)) +
    H.charge (96 * count m (tx + 8)) + H.charge (32 * count m (tx + 32))

/-- The second loop and the return. -/
theorem finish (needs : Needs p lib H d I start) (deep : 8 + d ≤ depth)
    (h : Kept p H layout sp g depth I start mem (header b.ins b.outs (count mem (tx + 8))
      (count mem (tx + 32)) version time ++ args link tx) cost s.mem)
    (run : Runs (here + 640) sp g s) (r0 : s.regs 0 = b.outRow) (r1 : s.regs 1 = 0)
    (r2 : s.regs 2 = word (count mem (tx + 32))) (r6 : s.regs 6 = readLE mem (tx + 32) 8)
    (r7 : s.regs 7 = word (count mem (tx + 32)))
    (spans : Spans (Reads p H ⟨sp, depth, layout.top⟩ mem) mem tx)
    (objects : GoObjects p H ⟨sp, depth, layout.top⟩ I (b.ranges (count mem (tx + 8))
      (count mem (tx + 32))) mem s.mem)
    (copied : (b.inputs mem tx).Copied mem s.mem) (canonical : link.toNat < 2 ^ 47)
    (first : readLE mem tx 4 = version.zeroExtend 64)
    (last : readLE mem (tx + 56) 4 = time.zeroExtend 64) :
    Served p lib (fun t => Runs link (sp + word 240) g t ∧ Cloned p H tx b t.regs mem t.mem ∧
      Kept p H layout sp g depth I start mem [] cost t.mem) s := by
  have few := spans.outs.1
  have outTable : (b.outs, 8 * count mem (tx + 32)) ∈
      b.ranges (count mem (tx + 8)) (count mem (tx + 32)) := by simp [CopyBlocks.ranges]
  have outRow : (b.outRow, 32 * count mem (tx + 32)) ∈
      b.ranges (count mem (tx + 8)) (count mem (tx + 32)) := by simp [CopyBlocks.ranges]
  have inTable : (b.ins, 8 * count mem (tx + 8)) ∈
      b.ranges (count mem (tx + 8)) (count mem (tx + 32)) := by simp [CopyBlocks.ranges]
  have inRow : (b.inRow, 96 * count mem (tx + 8)) ∈
      b.ranges (count mem (tx + 8)) (count mem (tx + 32)) := by simp [CopyBlocks.ranges]
  have pairs := objects.apart
  simp only [CopyBlocks.ranges, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true] at pairs
  have start_ : Copying p H layout sp g depth I start mem s.mem _ cost (b.outputs mem tx) 0
      s.mem := {
    kept := h
    rows := objects.owned _ outRow
    table := objects.owned _ outTable
    rowsFree := objects.free _ outRow
    tableFree := objects.free _ outTable
    gap := pairs.2.1.2.flip
    src := fun q lt => Reads.source (spans.output q lt)
    done := .start }
  refine (outputs (c := b.outputs mem tx) (from_ := readLE mem (tx + 32) 8) needs.code needs.user
    needs.flag (by omega) rfl (show count mem (tx + 32) < 2 ^ 62 by omega)
    ⟨Reads.source spans.outs, fun _ _ => rfl⟩ (by field_mem) (by field_mem)
    ⟨run, r0, r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r6,
      List.forall_mem_singleton.mpr r7⟩⟩, start_⟩).bind fun u at_ => ?_
  obtain ⟨run, -, cursor, regs, copying⟩ := at_
  have second := copying.copied h
  have objects := objects.after (objects.wrote copying.done.writes (by
    simp only [TableCopy.writes, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact outRow
    exact outTable))
  have others {a : Word} {n : Nat}
      (first : DisjointRead b.outRow (32 * count mem (tx + 32)) a n)
      (second : DisjointRead b.outs (8 * count mem (tx + 32)) a n) :
      ∀ i < n, u.mem (a + word i) = s.mem (a + word i) := by
    refine fun i hi => copying.done.writes.byte (a := a) (n := n) (fun r mem => ?_) hi
    simp only [TableCopy.writes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact first
    exact second
  have copied := copied.after (others pairs.2.2.1.flip pairs.2.1.1)
    (others pairs.1.2.2.flip pairs.1.1.flip)
  have whole := copying.kept
  refine Served.block (deliver whole.rebase needs.code needs.user run cursor
    (regs (2, word (count mem (tx + 32))) (.head _))) fun v ⟨run, k⟩ => ?_
  refine Served.block (leave k needs.code needs.user canonical run)
    fun w ⟨run, w0, w3, w1, w7, w6, w8, w9, w10, wmem⟩ => .done ⟨run, ?_, ?_⟩
  · have same (r : Word × Nat) (inside : r ∈ _) := k.same (.owned (objects.owned r inside))
    rw [wmem]
    exact {
      version := w0.trans first.symm
      ins := ⟨w3, w1, w7⟩
      outs := ⟨w6, w8, w9⟩
      lockTime := w10.trans last.symm
      records := ⟨copied.after (same _ inRow) (same _ inTable),
        second.after (same _ outRow) (same _ outTable), objects.apart⟩
      fresh := fun r inside => .of_owned ((objects.owned r inside).after k.effect.grown)
        (objects.free r inside) }
  rw [wmem]
  exact (whole.join k).forget nofun

/-- A 4-byte word as a widened one. -/
private theorem half (m : Memory) (a : Word) :
    readLE m a 4 = ((readLE m a 4).truncate 32).zeroExtend 64 := by
  simp only [readLE]
  bv_decide

/-- Every run of shallowCopyTx returns a copy of the transaction. -/
theorem shallowCopyTx_run (enter : GoEnter p H depth 16 here btcdAMD64ShallowCopyTx I start s)
    (needs : Needs p lib H d I start) (deep : 240 + d ≤ depth)
    (spans : Spans (Reads p H ⟨s.regs 4, depth, 16⟩ s.mem) s.mem tx)
    (room : charge H s.mem tx ≤ H.room s.mem) (ptr : s.regs 0 = tx) :
    Served p lib (fun t => Back s t ∧ (∃ b, Cloned p H tx b t.regs s.mem t.mem) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 8)] (charge H s.mem tx) s.mem
        t.mem) s := by
  have low : layout.frame ≤ depth := (show 232 ≤ 240 + d by omega).trans deep
  have wide : 232 + (8 + d) ≤ depth := by omega
  have kept := Kept.opening (L := layout) (d := 8 + d) enter wide (by decide)
  have top : s.regs 4 - word 232 + word 232 = s.regs 4 := BitVec.sub_add_cancel _ _
  have up : s.regs 4 - word 232 + word 240 = s.regs 4 + 8 := by rw [word, word]; bv_decide
  have run : Runs here (s.regs 4 - word 232 + word 232) (s.regs 14) s := by
    rw [top]
    exact enter.run
  have spans : Spans (Reads p H ⟨s.regs 4 - word 232, 8 + d, layout.top⟩ s.mem) s.mem tx :=
    spans.mono fun _ r => r.callee (k := 232) enter.frame.held wide
      (show 232 + 8 + 8 ≤ 232 + 16 by decide)
  unfold charge at room ⊢
  refine (tables needs le_rfl kept run ptr spans (half _ _) (half _ _) (by omega)).bind
    fun t ⟨ins, outs, run, k, objects⟩ => ?_
  refine (copyInputs needs le_rfl k run spans objects room).bind ?_
  rintro u ⟨b, rfl, rfl, r0, run, r1, r2, r6, r7, k, objects, copied⟩
  refine (finish needs le_rfl k run r0 r1 r2 r6 r7 spans objects copied enter.canonical (half _ _)
    (half _ _)).mono fun v ⟨run, reply, k⟩ => ⟨by rwa [up] at run, ⟨b, reply⟩, ?_⟩
  simpa using Kept.close enter k low

end BtcLean.Impl.ISA.X86.Clone
