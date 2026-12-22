import BtcLean.Impl.ISA.X86.EngineWitnessSigPublication
import BtcLean.Impl.ISA.X86.ExecuteSigDispatch

/-!
  # Two enclosing returns after CHECKSIG

  Checked claims:
  * Both measured links are intact at the dispatcher.
  * The dispatcher and opcode method both return nil to Step.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}

/-- These caller reads agree with the charged dispatch even after
the CALL itself has pushed its link. -/
theorem EqualKept.afterCall {linkPC : Word} (kept : EqualKept s.mem y.mem)
    (link : s.mem = storeLE 8 w.mem (dupBase (child old) + 128)
      linkPC)
    (off n : Nat) (fit : off + n ≤ 440) :
    readLE y.mem (child old + word off) n = readLE w.mem (child old + word off) n := by
  have span : RV64.Span (prior 2) (child old) 440 := priorSpan (by decide)
  have clear : DisjointRead 0x7000 ((child old).toNat - 0x7000) (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have depth : DisjointRead (window 0 + 296) 8 (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have push : DisjointRead (dupBase (child old) + 128) 8 (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  rw [kept _ _ (span.field off n fit) (clear.field off n fit) (depth.field off n fit), link]
  exact (push.field off n fit).read_store ..

variable {addr width : Word}

/-- The dispatcher and opcode helper can reload the original
two saved callers and both actual links after CHECKSIG. -/
theorem SigStoredAt.linksWith {bits : Word} (stored : SigStoredAt s e f addr width)
    (orig : SigOrigin s e bits)
    (call : CheckSigCall m sig h signature key z s) :
    readLE f.mem (child old + 32) 8 = child old + 112 ∧
    readLE f.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE f.mem (child old + 112) 8 = child old + 368 ∧
    readLE f.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 ∧
    SavedCalls f.mem (child old) (window 0) 0x7318 0x5000 ∧ f.fsBase = 0 := by
  obtain ⟨⟨_, w, _, _, charged, _, entry⟩, _⟩ := call
  have eq := (stored.higherWith orig).afterCall entry.memory
  obtain ⟨a, b, c, d⟩ := charged.links (separate (by decide) (by decide) (by decide))
  refine ⟨(eq 32 8 (by decide)).trans a, (eq 40 8 (by decide)).trans b,
    (eq 112 8 (by decide)).trans c, (eq 120 8 (by decide)).trans d,
    charged.saved.keep ?_, stored.2.2.2.2.2.1.trans entry.thread.2⟩
  intro off fit
  simpa [word, BitVec.add_assoc, BitVec.ofNat_add] using eq (368 + off) 8 (by omega)

/-- With clear flags the two checked returns recover their saved caller words. -/
theorem SigStoredAt.links (stored : SigStoredAt s e f addr width) (orig : SigOrigin s e)
    (call : CheckSigCall m sig h signature key z s) :
    readLE f.mem (child old + 32) 8 = child old + 112 ∧
    readLE f.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE f.mem (child old + 112) 8 = child old + 368 ∧
    readLE f.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 ∧
    SavedCalls f.mem (child old) (window 0) 0x7318 0x5000 ∧ f.fsBase = 0 :=
  stored.linksWith orig call

/-- The same handler state preserves all caller-protected memory. -/
theorem SigStoredAt.keptWith {bits : Word} (stored : SigStoredAt s e f addr width)
    (orig : SigOrigin s e bits)
    (call : CheckSigCall m sig h signature key z s) : Core.Heap.Preserved live old 296 m f.mem := by
  obtain ⟨⟨_, _, _, _, _, _, entry⟩, _⟩ := call
  exact entry.kept.trans (stored.higherWith orig).kept

/-- With clear flags the original image survives the write. -/
theorem SigStoredAt.kept (stored : SigStoredAt s e f addr width) (orig : SigOrigin s e)
    (call : CheckSigCall m sig h signature key z s) : Core.Heap.Preserved live old 296 m f.mem :=
  stored.keptWith orig call

/-- Both enclosing checked RETs forward the actual nil result
through +624 and finally to Step+331. -/
theorem SigStoredAt.leaveWith {bits : Word} (stored : SigStoredAt s e f addr width)
    (orig : SigOrigin s e bits)
    (call : CheckSigCall m sig h signature key z s) (code : DispatchImages permissions live old m)
    (kept : Core.Heap.Preserved live old 296 m f.mem := stored.keptWith orig call)
    (links :
    readLE f.mem (child old + 32) 8 = child old + 112 ∧
    readLE f.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE f.mem (child old + 112) 8 = child old + 368 ∧
    readLE f.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 ∧
    SavedCalls f.mem (child old) (window 0) 0x7318 0x5000 ∧ f.fsBase = 0 :=
      stored.linksWith orig call) :
    ∃ result, EqualReturns f result := by
  have dispatch := code.dispatch.after kept
  have execute := code.execute.after kept
  obtain ⟨first, link, second, dest, saved, tls⟩ := links
  obtain ⟨_, pc, top, _, thread, _, lo, hi, _⟩ := id stored
  have read : UserSpan permissions.readable (child old) 440 := readable (by decide)
  obtain ⟨a, mid, path, op, jump, addr, rsp, _, g, fs, l, r, mem, tag, obj⟩ :=
    leaveSigDispatch (r := f.regs) (f := f.flags) (fs := f.fsBase)
      dispatch.1 dispatch.2.1 read top first link
  rw [← pc] at path
  obtain ⟨b, result, via, step, ret, here, stack, bp, tg, seg, low, high, heap, tab, ptr⟩ :=
    leaveOpcode (m := mid.mem) (r := mid.regs) (f := mid.flags) (fs := mid.fsBase)
      (by rw [mem]; exact execute.1) execute.2.1 read rsp
      (by rw [mem]; exact second) (by rw [mem]; exact dest)
  rw [← addr] at via
  refine ⟨result, ⟨mid, ⟨a, mid, path, op, jump, rfl⟩, addr, b, result, via, step, ret, rfl⟩,
    here, stack, bp, ⟨tg.trans (g.trans thread), seg.trans (fs.trans tls)⟩,
    ⟨low.trans (l.trans lo), high.trans (r.trans hi)⟩, ⟨tab.trans tag, ptr.trans obj⟩,
    heap.trans mem, ?_⟩
  rw [heap, mem]
  exact saved

/-- With clear flags both checked epilogues restore Step. -/
theorem SigStoredAt.leave (stored : SigStoredAt s e f addr width) (orig : SigOrigin s e)
    (call : CheckSigCall m sig h signature key z s) (code : DispatchImages permissions live old m)
    (kept : Core.Heap.Preserved live old 296 m f.mem := stored.kept orig call)
    (links :
    readLE f.mem (child old + 32) 8 = child old + 112 ∧
    readLE f.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE f.mem (child old + 112) 8 = child old + 368 ∧
    readLE f.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 ∧
    SavedCalls f.mem (child old) (window 0) 0x7318 0x5000 ∧ f.fsBase = 0 :=
      stored.links orig call) :
    ∃ result, EqualReturns f result :=
  stored.leaveWith orig call code kept links

/-- The dispatcher and opcode helper can reload the original
two saved callers and both actual links after CHECKSIG. -/
theorem SigStored.links (stored : SigStored s e f) (orig : SigOrigin s e)
    (call : CheckSigCall m sig h signature key z s) :
    readLE f.mem (child old + 32) 8 = child old + 112 ∧
    readLE f.mem (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE f.mem (child old + 112) 8 = child old + 368 ∧
    readLE f.mem (child old + 120) 8 = btcdAMD64EngineStepBase + 331 ∧
    SavedCalls f.mem (child old) (window 0) 0x7318 0x5000 ∧ f.fsBase = 0 :=
  SigStoredAt.links (addr := 0) (width := 0) stored orig call

/-- The same handler state preserves all caller-protected memory. -/
theorem SigStored.kept (stored : SigStored s e f) (orig : SigOrigin s e)
    (call : CheckSigCall m sig h signature key z s) : Core.Heap.Preserved live old 296 m f.mem :=
  SigStoredAt.kept (addr := 0) (width := 0) stored orig call

/-- Both enclosing checked RETs forward the actual nil result
through +624 and finally to Step+331. -/
theorem SigStored.leave (stored : SigStored s e f) (orig : SigOrigin s e)
    (call : CheckSigCall m sig h signature key z s) (code : DispatchImages permissions live old m) :
    ∃ result, EqualReturns f result :=
  SigStoredAt.leave (addr := 0) (width := 0) stored orig call code
    (stored.kept orig call) (stored.links orig call)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
