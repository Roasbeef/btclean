import BtcLean.Impl.ISA.X86.VerifyUnlockFindReadFrame

/-!
  # The checked call of GetScriptOp during deletion

  The caller saves its real link and passes the iterator by reference.
  The null reader uses the existing all-suffix theorem and returns to
  the AL test with the actual cursor and opcode.

  Checked claims:
  * Both the call and the nested RET are checked steps.
  * The original start and deletion count survive the reader.
  * The cursor and returned Boolean follow the independent token read.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

open BtcLean.Impl.ISA.TokenizerImages

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked call and return produce the independent read result,
preserve the live registers and change only the reader's footprint. -/
theorem FindReady.invoke
    (ready : FindReady hash signature buffer r i bytes deleted s)
    (size : hash.length = 20) (limit : i ≤ 25) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreAMD64FindAndDeleteBase + 425 ∧
      t.fsBase = s.fsBase ∧ FindSlots i deleted t ∧ FindReadFrame s.mem t.mem ∧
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
  have input := effects.inputs ready.inputs size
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
