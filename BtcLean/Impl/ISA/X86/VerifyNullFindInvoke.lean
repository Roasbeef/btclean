import BtcLean.Impl.ISA.X86.VerifyNullFindReady

/-!
  # The x86 null search calls GetScriptOp on the retained suffix

  Checked claims:
  * The reader receives the actual cursor and a range ending after the final opcode.
  * The linked call and return implement the independent read of that suffix.
  * The reader preserves the saved registers and frames its memory writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp low)
open Eval.Deletion Eval.InlineInsert
open BtcLean.Script (payToPubKeyHashScript)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {m heap : Memory} {array cursor data : Word}
  {r : Nat → Word} {bytes frag : List UInt8} {flags : Script.Flags}
  {i n h deleted : Nat} {origin start v u entry s t z stub back done out x y : State}
  {last first middle after : State}
  [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.ISA.TokenizerImages

/-- The reader entry covers the actual unconsumed suffix, including
the empty suffix. Neither reference overlaps its code or input bytes. -/
theorem NullFindObjects.reader (input : NullFindObjects hash m)
    (size : hash.length = 20) (limit : i ≤ 25)
    (pos : readLE m (findSP + 72) 8 = lockAt i) :
    findArea.Entry 88 coreAMD64GetOpBase coreAMD64GetOp m (lockAt i) (scriptCode + 25)
      ((Script.payToPubKeyHashScript hash).drop i) := by
  have code : Mapped coreAMD64GetOpBase coreAMD64GetOp m :=
    (input.source.inputs (off := 0) (n := 1) size (by decide) (by decide)).2.1.code
  have len := Spend.keyHashLength size
  have tail := input.script.drop (show i ≤ (Script.payToPubKeyHashScript hash).length by omega)
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, code, ?_, tail, pos⟩
  all_goals try exact separate (by decide) (by decide +kernel) (by decide +kernel)
  rw [List.length_drop, len]
  have addr : (lockAt i).toNat = 0x27510 + i := by
    simp only [lockAt, BitVec.toNat_add, show scriptCode.toNat = 0x27510 from rfl,
      word, BitVec.toNat_ofNat]
    omega
  have clear (a : Word) (k : Nat) (low : a.toNat + k ≤ 0x27510) :
      DisjointRead a k (lockAt i) (25 - i) :=
    separate (by omega) (by omega) (Or.inl (by omega))
  exact ⟨clear _ _ (by decide), clear _ _ (by decide), clear _ _ (by decide)⟩

/-- The linked call and return produce the independent read result,
preserve the live registers and change only the reader's footprint. -/
theorem NullFindReady.invoke
    (ready : NullFindReady hash r i bytes s)
    (size : hash.length = 20) (limit : i ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreAMD64FindAndDeleteBase + 425 ∧
      t.fsBase = s.fsBase ∧ FindSlots i 0 t ∧ FindReadFrame s.mem t.mem ∧
      Core.ReadResult ((Script.payToPubKeyHashScript hash).drop i) (lockAt i)
        (readLE t.mem (findSP + 72) 8) (readLE t.mem (findSP + 68) 4) (t.regs 0) := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := ready.inputs.source.findCode size
  obtain ⟨_, u, path, pc, tls, mem, rsp, it, dst, high, null, keep⟩ :=
    readerCall (f := s.flags) (fs := s.fsBase) code ex ready.slots.stack ready.saved.1
      ready.inputs.length (readable (by decide)) (readable (by decide))
      (writable (by decide) (by decide))
  rw [← ready.pc] at path
  change CheckedTrace permissions s u at path
  have area : GetOp.area u.regs = findArea := by
    unfold GetOp.area
    rw [rsp, it, dst]
    rfl
  have effects : FindReads s.mem u.mem := by
    intro a n gap _
    rw [mem]
    exact (gap.storeField 88 8 (by decide)).read_store _ _
  have input := ready.inputs.afterReads effects size
  have pos : readLE u.mem (findSP + 72) 8 = lockAt i := by
    rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact ready.locals.input
  have entry := input.reader size limit pos
  rw [← area, ← high] at entry
  have link : readLE u.mem (u.regs 4) 8 = coreAMD64FindAndDeleteBase + 425 := by
    rw [rsp, mem]
    exact Scan.read_eight _ _ _
  obtain ⟨text, read, write, parse⟩ :=
    findAccess (i := i) (n := ((Script.payToPubKeyHashScript hash).drop i).length)
      (by rw [List.length_drop, Spend.keyHashLength size]; omega)
  have seg := tls.trans ready.frame.1
  have guard : (GetOp.area u.regs).Clear 88 (u.fsBase + 40) 8 := by
    rw [area, seg]
    exact ⟨separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have ret : (GetOp.area u.regs).Clear 88 (u.regs 4) 8 := by
    rw [area, rsp]
    exact ⟨separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have access : GetOp.ReaderAccess permissions coreAMD64GetOpBase u.fsBase u.regs
      (lockAt i) ((Script.payToPubKeyHashScript hash).drop i).length :=
    ⟨text, readable (by rw [seg]; decide), by rw [area]; exact read,
      by rw [area]; exact write, by rw [area]; exact parse⟩
  have call := GetOp.checked_getScriptOp (f := u.flags) entry guard ret access
    (by rw [link]; decide) null
  obtain ⟨_, t, run, _, step, site, fs, regs, same, result⟩ := id call
  rw [← pc] at run
  rw [link] at site
  rw [area] at same
  rw [it, dst] at result
  obtain ⟨top, bx, bp, a, b, c, d⟩ := regs
  rw [rsp, BitVec.sub_add_cancel] at top
  refine ⟨t, path.trans (run.tail step), site, fs.trans tls, ?_,
    FindReadFrame.ofPreserved (by rw [← mem]; exact same), result⟩
  exact ⟨top, bx.trans ((keep _ (by simp)).trans ready.slots.cursor),
    bp.trans ((keep _ (by simp)).trans ready.slots.remaining),
    a.trans ((keep _ (by simp)).trans ready.slots.signed),
    b.trans ((keep _ (by simp)).trans ready.slots.removed),
    c.trans ((keep _ (by simp)).trans ready.slots.pattern),
    d.trans ((keep _ (by simp)).trans ready.slots.stop)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
