import BtcLean.Impl.ISA.X86.EvalOverLoop
import BtcLean.Impl.ISA.X86.EvalOverReturn

/-!
  # The first excess operation on the x86-64 singleton path

  The count check precedes the dispatch table. A failed check
  skips the remaining execution and leaves the original stack
  available to the caller for destruction.

  Checked claims:
  * Reading and charging the 202nd OP_NOP returns false.
  * The caller regains the singleton, its registers, the final
    count and the optional operation count error.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {response : State → Option State}
  {holds : Memory → Prop} {s t : State}

/-- The failed interpreter has restored its caller and preserved the
singleton. The counter records 202, and the last write outside the
interpreter frame is the optional operation count error. -/
structure CountFailure (holds : Memory → Prop) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret fresh : Word) (t : State) : Prop where
  /-- Control reaches the caller's saved return address. -/
  pc : t.pc = ret
  /-- The thread segment remains unchanged. -/
  tls : t.fsBase = fs
  /-- The callee restores its caller's saved registers. -/
  restored : GetOp.Restored r t.regs
  /-- The interpreter reports failure. -/
  no : t.regs 0 = 0
  /-- The charged operation count is exactly 202. -/
  count : (readLE t.mem (sp + 100#64) 4).truncate 32 = 202
  /-- The caller still owns one element and capacity one. -/
  header : Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24)
  /-- The original element is intact. -/
  item : holds t.mem
  /-- Outside the two frames and main header, live reads reflect
  only the original execution data writes and the final error. -/
  writes : ∃ out, t.mem = countError out err ∧
    ∀ a j, Numeric.Outside live low (r 7) a j → DisjointRead sp 1848 a j →
      readLE out a j = readLE (pending err (r 9) m) a j

/-- The supplied status slot contains SCRIPT_ERR_OP_COUNT. -/
theorem CountFailure.status
    (h : CountFailure holds live r m low sp fs err ret fresh t) (nz : err ≠ 0) :
    (readLE t.mem err 4).truncate 32 = 6 := by
  obtain ⟨_, same, _⟩ := h.writes
  rw [same, countError, ite_eq_right nz, Btcd.RiscV.readLE_store32]
  rfl

namespace Copy

/-- An OP_NOP just read at count 201 takes the operation count error
branch and returns with the singleton intact, regardless of any suffix. -/
theorem ItemFrame.returns_excess {mem : Memory} {fl : Flags} {rs : Nat → Word}
    (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh mem)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (exReader : UserSpan p.executable (base + 0xd3b0) TokenizerImages.coreAMD64GetOp.size)
    (bp : rs 5 = sp + 1840) (ok : rs 0 = 1)
    (opcode : readLE mem (sp + 180#64) 4 = 97)
    (count : (readLE mem (sp + 100#64) 4).truncate 32 = 201)
    (keep : ∀ {mem}, holds mem → holds (countError mem err)) :
    Returns p ⟨base + 533, rs, fl, mem, fs⟩
      (CountFailure holds live r m low sp fs err ret fresh) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.exit.image 0 2048
  have ex := region_span frame.exit.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have size : (readLE mem (sp + 296#64) 8 - readLE mem (sp + 288#64) 8).toNat ≤ 520 := by
    have last := frame.empty.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at last
    rw [frame.empty.1, last]
    decide
  obtain ⟨_, ⟨pc, ys, g, out, seg⟩, path, dest, _, thread, same, charged, _, fp, _⟩ :=
    chargeNop (f := fl) (fs := fs) (n := 201) code bp frame.exit.access frame.exit.write
      ok frame.version size opcode count le_rfl ex
  dsimp only at dest thread same charged fp
  rw [ite_eq_right (by decide)] at dest
  subst pc seg out
  have later := frame.after reserved env exReader path (NopWrites.count sp mem)
  apply Returns.prepend path
  obtain ⟨before, t, trace, dec, step, link, tls, saved, no, memory⟩ :=
    returns_countError (f := g) later.exit (fp.trans bp)
  refine ⟨before, t, trace, dec, step, link, tls, saved, no, ?_, ?_, ?_,
    _, memory, later.prior⟩
  · rw [memory, countError_read (fun nz => (frame.exit.out nz).2.field 100 4 (by decide)),
      charged]
    rfl
  · rw [memory]
    exact later.header.after fun i hi =>
      countError_read (fun nz => (reserved.status nz).2.field i 8 hi)
  · rw [memory]
    exact keep later.item

/-- The reader consumes the final OP_NOP and the count check rejects
it before dispatch. The interpreter restores its caller and returns
false with the singleton and status available. -/
theorem ItemSite.returns_overLimit
    (site : ItemSite holds p live r m base low sp fs err ret data stop fresh 0 s)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate 202 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data (op :: List.replicate 202 97).length)
    (keep : ∀ {mem}, holds mem → holds (countError mem err)) :
    Returns p s (CountFailure holds live r m low sp fs err ret fresh) := by
  obtain ⟨⟨pc, rs, fl, mem, seg⟩, run, addr, tls, ⟨_, bp, _⟩, ok, frame, _, opcode, count⟩ :=
    site.readOverLimit prog reserved env inputs
  dsimp only at addr tls bp ok frame opcode count
  subst pc seg
  exact Returns.prepend run
    (frame.returns_excess reserved env prog.reader.exec bp ok opcode count keep)

end Copy

end BtcLean.Impl.ISA.X86.Eval
