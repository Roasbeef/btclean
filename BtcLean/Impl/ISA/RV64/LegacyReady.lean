import BtcLean.Impl.ISA.RV64.LegacyClone

/-!
  # From the separator filter to the first edit in RV64 calcSignatureHash

  Checked claims:
  * The transaction copy runs to its return and its header moves into the
    frame.
  * The copy lies in new blocks that no later write to the frame reaches.
  * The first edit loop is ready to run.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s t v : State}
  {b : Spend.CopyBlocks}

/-- What the return of the copy leaves alone in terms of the outer call. -/
private theorem copy_calm (env : Env p H S c code m) (frame : Frame p H S c size)
    (reply : Clone.Reply p H c.clone m b v) :
    Calm H S c (Clone.cost H m c.tx) m v.mem ∧
      ∀ i < 296, i < 8 ∨ 16 ≤ i → v.mem (c.sp + word i) = m (c.sp + word i) := by
  have deep := frame.deep
  have spared {x : Word} (safe : H.Safe c.sp m x)
      (off : 232 ≤ (x - (c.sp - word 232)).toNat ∧ 8 ≤ (x - (c.sp + word 8)).toNat) :
      v.mem x = m x := by
    refine reply.kept x (safe.deeper ?_) off.1 ?_
    · change (c.sp - word 232).toNat ≤ _
      rw [below_nat (by omega)]
      omega
    change 8 ≤ (x - (c.sp - word 232 + 240)).toNat
    convert off.2 using 3
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  suffices still : ∀ i < 296, i < 8 ∨ 16 ≤ i → v.mem (c.sp + word i) = m (c.sp + word i) by
    refine ⟨⟨reply.grown, fun x safe off => spared safe ⟨?_, ?_⟩,
      fun i hi => still _ (by omega) (by omega)⟩, still⟩
    · exact frame.off_low off (by omega) (by decide)
    exact frame.off_high (off := 8) (n := 8) off (by decide)
  intro i hi off
  refine spared (env.area.2 i hi) ?_
  have bound := c.sp.isLt
  have top := (frame.high (off := 0) (n := 296) frame.write (by decide)).1
  rw [show c.sp + word 0 = c.sp from BitVec.add_zero _] at top
  constructor
  · rw [BitVec.toNat_sub, below_nat (by omega), word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The blocks of the copy have room of their own. -/
private theorem copy_place (env : Env p H S c code m) (frame : Frame p H S c size)
    (reply : Clone.Reply p H c.clone m b v) : Place p (c.copy b m) := by
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have area {P : Word → Prop} (h : Span P (c.sp - word S.depth) (S.depth + 296)) :
      Span P c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) h (by decide)
  have free {r : Word × Nat} (mem : r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)))
      {a : Word} {n : Nat} (used : Span (H.live m) a n) : DisjointRead r.1 r.2 a n :=
    GoHeap.free_apart (reply.fresh r mem) used
  have ins : (b.ins, 8 * count m (c.tx + 8)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have outs : (b.outs, 8 * count m (c.tx + 32)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have inRow : (b.inRow, 96 * count m (c.tx + 8)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have outRow : (b.outRow, 32 * count m (c.tx + 32)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have stack : Span (H.live m) c.sp 296 := env.area.mono fun _ safe => safe.live
  have flag : Span (H.live m) btcdRV64Barrier 4 := env.barrier.1.mono fun _ h => h.safe.live
  obtain ⟨rows, inIns, outIns, inOuts, outOuts⟩ := reply.pairs
  exact {
    text := frame.code _ main
    aligned := frame.aligned
    write := area frame.write
    read := area frame.read
    ins := reply.read _ ins
    insAligned := reply.lined _ ins
    outs := reply.read _ outs
    outsAligned := reply.lined _ outs
    inRow := reply.write _ inRow
    inAligned := reply.lined _ inRow
    outRow := reply.write _ outRow
    outAligned := reply.lined _ outRow
    barrier := ⟨by decide, env.barrier.1.mono fun _ h => h.read⟩
    frame := by
      intro r mem
      simp only [Copy.rows, Call.copy, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact free inRow stack
      exact free outRow stack
    insAway := by
      intro r mem
      simp only [Copy.writes, Copy.rows, Call.copy, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact (free ins stack).flip
      · exact inIns
      exact outIns
    outsAway := by
      intro r mem
      simp only [Copy.writes, Copy.rows, Call.copy, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact (free outs stack).flip
      · exact inOuts
      exact outOuts
    barrierAway := by
      intro r mem
      simp only [Copy.writes, Copy.rows, Call.copy, List.mem_cons, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | rfl | rfl
      · intro i hi
        have away := frame.off_high (off := 0) (n := 296) (env.barrier.1.2 i hi).away (by decide)
        rwa [show c.sp + word 0 = c.sp from BitVec.add_zero _] at away
      · exact free inRow flag
      exact free outRow flag
    apart := rows }

/-- From the return of the copy to the first edit loop. -/
private theorem copied (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (reply : Clone.Reply p H c.clone m b v) (slots : Slots c method m) {ptr len cap : Word}
    (script : readLE m (c.sp + 136) 8 = ptr ∧ readLE m (c.sp + 64) 8 = len ∧
      readLE m (c.sp + 56) 8 = cap) :
    CheckedArrives p v (Ready p H S c method ptr len cap m b) := by
  obtain ⟨calm, still⟩ := copy_calm env frame reply
  have quiet : c.Quiet m v.mem := fun i hi off => still i hi (by omega)
  have place := copy_place env frame reply
  have live := env.after frame calm
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have away := place.codeAway _ List.mem_cons_self
  have stack : v.regs 2 = c.sp := reply.stack.trans (BitVec.sub_add_cancel _ _)
  obtain ⟨d, move, dpc, dr, dm⟩ := signingLocal (r := v.regs) (live.loaded _ main).2 place.text
    away place.write place.aligned stack
  rw [show btcdRV64CalcSignatureHashBase + 136 = v.pc from reply.pc.symm] at move
  have first : Changes c.inner v.mem d.mem := by rw [dm]; exact body_inner
  have mid := live.after frame (frame.inner first)
  have even := place.aligned
  obtain ⟨e, fill, epc, esp, eg, em⟩ := signingBegin (r := d.regs) (mid.loaded _ main).2 place.text
    (by rw [dr]; exact stack) (away.storeField 72 64 (by change 136 ≤ 296; decide))
    (place.read.field 144 64 (by change 208 ≤ 296; decide))
    (place.write.field 72 64 (by change 136 ≤ 296; decide))
    (by change (c.sp + 144).toNat % 8 = 0
        rw [BitVec.toNat_add]; simp only [BitVec.reduceToNat]
        change c.sp.toNat % 8 = 0 at even
        omega)
    (by change (c.sp + 72).toNat % 8 = 0
        rw [BitVec.toNat_add]; simp only [BitVec.reduceToNat]
        change c.sp.toNat % 8 = 0 at even
        omega)
  rw [← dpc] at fill
  have inner : Changes c.inner v.mem e.mem := by
    rw [em]
    exact first.trans header_inner
  have last := live.after frame (frame.inner inner)
  obtain ⟨t, load, tpc, tsp, tg, t5, t6, t7, t8, t9, t10, tm⟩ := signingCursor (r := e.regs)
    (last.loaded _ main).2 place.text place.read place.aligned esp
  rw [← epc] at load
  have settled := tm
  rw [em, dm] at tm
  change t.mem = copyVerifier (signingBody v.mem c.sp v.regs) (c.sp + 144) (c.sp + 72) 8 at tm
  have words := header_words (m := v.mem) (r := v.regs) (sp := c.sp)
  have whole : Changes c.inner v.mem t.mem := by rw [settled]; exact inner
  have step := frame.inner whole
  have stay {r : Word × Nat} (mem : r ∈ b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)))
      {i : Nat} (hi : i < r.2) : t.mem (r.1 + word i) = v.mem (r.1 + word i) :=
    step.kept _ (GoHeap.fresh_safe env.whole (reply.fresh r mem i hi) (reply.live r mem i hi))
      (env.free_off frame (reply.fresh r mem i hi))
  have ins : (b.ins, 8 * count m (c.tx + 8)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have outs : (b.outs, 8 * count m (c.tx + 32)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have inRow : (b.inRow, 96 * count m (c.tx + 8)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have outRow : (b.outRow, 32 * count m (c.tx + 32)) ∈
      b.ranges (count m (c.tx + 8)) (count m (c.tx + 32)) := by simp [Spend.CopyBlocks.ranges]
  have fixed : Fixed (c.copy b m) v.mem :=
    ⟨(live.loaded _ main).2, live.barrier.2, reply.inSlot, reply.outSlot⟩
  have saved := (slots.after quiet).after (Call.quiet_inner whole)
  have same (off : Nat) (low : 16 ≤ off) (fits : off + 8 ≤ 296) :
      readLE v.mem (c.sp + BitVec.ofNat 64 off) 8 = readLE m (c.sp + BitVec.ofNat 64 off) 8 := by
    refine Spend.read_same (a := c.sp + BitVec.ofNat 64 off) (size := 8) (off := 0) ?_ (by simp)
      |> fun h => by simpa [word] using h
    intro b hb
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact still (off + b) (by omega) (by omega)
  have slot (off : Nat) (away : off + 8 ≤ 72 ∨ off = 136) (low : 16 ≤ off) :
      readLE e.mem (c.sp + BitVec.ofNat 64 off) 8 = readLE m (c.sp + BitVec.ofNat 64 off) 8 := by
    have clear (a n : Nat) (fits : a + n ≤ 240) (gap : off + 8 ≤ a ∨ a + n ≤ off) :
        DisjointRead (c.sp + BitVec.ofNat 64 a) n (c.sp + BitVec.ofNat 64 off) 8 := by
      apply DisjointRead.atOffsets
      intro j
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [em, dm]
    refine (copyVerifier_span _ (c.sp + 144) (c.sp + 72) 8 8 le_rfl (by decide) _ _
      (clear 72 64 (by decide) (by omega))).trans (.trans ?_ (same off low (by omega)))
    have away (a n : Nat) (low : 144 ≤ a) (high : a + n ≤ 240) (m : Memory) (x : Word) :
        readLE (storeLE n m (c.sp + BitVec.ofNat 64 a) x) (c.sp + BitVec.ofNat 64 off) 8 =
          readLE m (c.sp + BitVec.ofNat 64 off) 8 :=
      (clear a n high (by omega)).read_store _ _
    unfold signingBody
    refine (away 200 4 (by decide) (by decide) _ _).trans ?_
    refine (away 192 8 (by decide) (by decide) _ _).trans ?_
    refine (away 184 8 (by decide) (by decide) _ _).trans ?_
    refine (away 176 8 (by decide) (by decide) _ _).trans ?_
    refine (away 168 8 (by decide) (by decide) _ _).trans ?_
    refine (away 160 8 (by decide) (by decide) _ _).trans ?_
    refine (away 152 8 (by decide) (by decide) _ _).trans ?_
    exact away 144 4 (by decide) (by decide) _ _
  have now := saved
  rw [settled] at now
  dsimp only at words
  rw [← tm] at words
  have header : Header (c.copy b m) method t.mem :=
    ⟨words.2.1.trans reply.ins.1, words.2.2.1.trans reply.ins.2.1,
      words.2.2.2.1.trans reply.ins.2.2, words.2.2.2.2.1.trans reply.outs.1,
      words.2.2.2.2.2.1.trans reply.outs.2.1, words.2.2.2.2.2.2.1.trans reply.outs.2.2,
      saved.mode, saved.kind⟩
  refine ⟨t, move.trans (fill.trans load), {
    start := {
      pc := tpc
      stack := tsp
      thread := by rw [tg, eg, dr]; exact reply.thread
      count := by rw [t5, ← settled]; exact header.numIn
      script := ⟨t6.trans ((slot 64 (by decide) (by decide)).trans script.2.1),
        t7.trans ((slot 136 (by decide) (by decide)).trans script.1),
        t8.trans ((slot 56 (by decide) (by decide)).trans script.2.2)⟩
      index := t9.trans now.index
      cursor := t10
      mem := rfl }
    place := place
    fixed := fixed.after place ((Call.inner_frame whole).mono (by simp [Copy.writes, Call.copy]))
    head := header
    version := words.1.trans reply.version
    lockTime := words.2.2.2.2.2.2.2.trans reply.lockTime
    input := fun j hj i hi => ?_
    output := fun j hj i hi => ?_
    read := reply.read
    fresh := reply.fresh
    live := fun r mem i hi => step.grown.live _ (reply.live r mem i hi)
    slots := saved
    calm := by simpa using calm.trans step }⟩
  · refine Eq.trans ?_ (reply.input j hj i hi)
    have eq := stay inRow (i := 96 * j + i) (by dsimp only; omega)
    simpa only [Copy.input, Call.copy, Spend.rowAt, word, BitVec.ofNat_add,
    BitVec.add_assoc] using eq
  refine Eq.trans ?_ (reply.output j hj i hi)
  have eq := stay outRow (i := 32 * j + i) (by dsimp only; omega)
  simpa only [Copy.output, Call.copy, Spend.rowAt, word, BitVec.ofNat_add,
    BitVec.add_assoc] using eq

/-- Reads of the saved script. -/
private theorem script_words {r : Nat → Word} {sp : Word} :
    readLE (signingScript m sp r) (sp + 136) 8 = r 10 ∧
    readLE (signingScript m sp r) (sp + 64) 8 = r 11 ∧
    readLE (signingScript m sp r) (sp + 56) 8 = r 12 := by
  unfold signingScript
  refine ⟨?_, ?_, ?_⟩ <;>
    (repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]) <;>
    exact Scan.read_eight _ _ _

/-- After the separator filter the copy runs and the first edit loop is
ready. The memory before the copy differs from the one after the filter only in
the frame. -/
theorem Filtered.copy (done : Filtered p H S c code method m s) (env : Env p H S c code s.mem)
    (frame : Frame p H S c code.length) (room : Clone.cost H s.mem c.tx ≤ H.room s.mem)
    (copies : Clone.Copies p lib H) :
    Served p lib (fun t => ∃ heap b, Calm H S c 0 s.mem heap ∧
      Ready p H S c method (s.regs 10) (word (removeCodeSeparators code).length) (s.regs 12)
        heap b t) s := by
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have text := frame.code _ main
  have area {P : Word → Prop} (h : Span P (c.sp - word S.depth) (S.depth + 296)) :
      Span P c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) h (by decide)
  have call := signingCopy (r := s.regs) (env.loaded _ main).2 text
    (Deletion.codeApart (area frame.write) text.2) (area frame.write) (area frame.read)
    frame.aligned done.stack
  rw [← done.pc] at call
  refine Served.block call fun u ⟨upc, link, sp, g, mem, x10⟩ => ?_
  have writes : Changes c.inner s.mem u.mem := by rw [mem]; exact script_inner
  have step := frame.inner writes
  have here := env.after frame step
  have slots := done.slots.after (Call.quiet_inner writes)
  have entry := here.clone_entry frame rfl upc link sp (g.trans done.thread)
    (x10.trans done.slots.tx) (by
      rw [env.cost_after step]
      have := step.grown.room
      omega)
  refine (copies _ _ entry).bind fun v ⟨b, reply⟩ => ?_
  have saved := script_words (m := s.mem) (r := s.regs) (sp := c.sp)
  rw [← mem] at saved
  obtain ⟨t, path, ready⟩ := copied here frame reply slots
    ⟨saved.1, saved.2.1.trans done.len, saved.2.2⟩
  exact .code path (.done ⟨u.mem, b, step, ready⟩)

end BtcLean.Impl.ISA.RV64.Legacy
