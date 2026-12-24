import BtcLean.Impl.ISA.RV64.LegacySlots

/-!
  # The first comparison of RV64 calcSignatureHash

  The routine compares the signed index with the number of outputs before it
  does anything else.

  Checked claims:
  * The comparison finds exactly the exceptional SIGHASH_SINGLE case.
  * The exceptional case goes to the allocation of the digest, and the
    ordinary case to the separator filter.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size : Nat} {s : State}

/-- The state after the prologue and the comparison. The exceptional case goes
to the first allocation, and the ordinary case to the separator filter. -/
structure Begun (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (code : List UInt8)
    (method : UInt8) (m : Memory) (t : State) : Prop where
  /-- The next instruction. -/
  pc : t.pc = btcdRV64CalcSignatureHashBase +
    (if isSingle method.toUInt32 = true ∧ Spend.TxRead.count m (c.tx + 32) ≤ c.index then 84
      else 116)
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The script slice. -/
  slice : t.regs 10 = c.src ∧ t.regs 11 = word code.length ∧ t.regs 12 = word c.cap
  /-- The saved words. -/
  slots : Slots c method t.mem
  /-- The prologue writes only the frame. -/
  calm : Calm H S c 0 m t.mem

/-- The prologue and the comparison. -/
theorem Entry.begin (entry : Entry c code method s) (env : Env p H S c code s.mem)
    (frame : Frame p H S c code.length) (valid : c.index < Spend.TxRead.count s.mem (c.tx + 8)) :
    CheckedArrives p s (Begun p H S c code method s.mem) := by
  have deep := frame.deep
  have few := env.counts
  have main : (btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash) ∈ texts := by
    simp [texts]
  have text := frame.code _ main
  have write : Span p.writable c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) frame.write (by decide)
  have safe := Deletion.codeApart write text.2
  have top := write.1
  obtain ⟨a, save, pc, sp, g, mem, mode, x10, x11, x12, x14, x15⟩ :=
    signingSave (r := s.regs) (env.loaded _ main).2 text safe write frame.aligned entry.stack
      (by rw [entry.thread]; exact ⟨frame.guard, env.guard.mono fun _ h => h.read⟩)
      (by
        have bound := env.bound
        have area := c.sp.isLt
        rw [entry.thread, entry.stack, BitVec.add_assoc]
        simp only [BitVec.reduceNeg, BitVec.reduceAdd, BitVec.toNat_add, BitVec.reduceToNat]
        omega)
  rw [← entry.pc] at save
  have calm : Calm H S c 0 s.mem a.mem := by
    rw [mem]
    exact frame.calm signingSaved_frame fun i hi => saved_link hi
  have later := env.after frame calm
  have outs := calm.read (a := c.tx + BitVec.ofNat 64 40) (n := 8)
    (env.tx.header.field 40 8 (by decide))
  obtain ⟨t, test, tpc, tsp, tg, tm, t10, t11, t12⟩ :=
    signingSelect (r := a.regs) (method := method) (i := c.index)
      (count := Spend.TxRead.count s.mem (c.tx + 32)) (later.loaded _ main).2 text
      (by rw [mode, entry.kind])
      (by
        rw [x14, entry.tx]
        refine ⟨?_, (env.tx.header.field 40 8 (by decide)).mono fun _ h => h.read⟩
        have even := env.lined.header
        simp only [BitVec.toNat_add, BitVec.reduceToNat]
        omega)
      (by
        rw [x14, entry.tx]
        refine outs.trans ?_
        rw [Spend.TxRead.count, BitVec.add_assoc, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl)
      (x15.trans entry.index) (by omega) (by omega)
  rw [← pc] at test
  exact ⟨t, save.trans test, tpc, tsp.trans sp, tg.trans (g.trans entry.thread),
    ⟨t10.trans (x10.trans entry.slice.1), t11.trans (x11.trans entry.slice.2.1),
      t12.trans (x12.trans entry.slice.2.2)⟩, by rw [tm, mem]; exact entry.slots,
    by rw [tm]; exact calm⟩

/-- A free byte lies outside the stack area. -/
theorem Env.free_off (env : Env p H S c code m) (frame : Frame p H S c size)
    (free : ¬H.live m x) : c.Off S x := by
  unfold Call.Off
  by_contra! inside
  have used := (env.below frame (Nat.le_refl _) (Nat.le_refl _)).2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at used
  exact free used.live

end BtcLean.Impl.ISA.RV64.Legacy
