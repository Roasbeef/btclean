import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.ScriptHashFailed
import BtcLean.Impl.ISA.X86.ScriptHashEnterCode
import BtcLean.Impl.ISA.X86.ScriptHashHash

/-!
  # The start of VerifyScript on x86-64

  Checked claims:
  * From the entry the function reaches its first EvalScript call with two
    empty stacks.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open StackBlock (spots)

/-- The state at the entry of VerifyScript. -/
structure VerifyEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs : Word) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = verifyEntry
  /-- The stack pointer. -/
  top : u.regs 4 = R.sp + 760#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = R.g j
  /-- The return address. -/
  link : readLE u.mem (R.sp + 760#64) 8 = R.back
  /-- The first argument is the unlocking script. -/
  sigArg : u.regs 7 = R.sig
  /-- The second argument is the locking script. -/
  lockArg : u.regs 6 = R.lock
  /-- The third argument is the witness. -/
  witnessArg : u.regs 2 = R.witness
  /-- The fourth argument is the flag word. -/
  flagsArg : ((u.regs 1).truncate 32).zeroExtend 64 = R.flags
  /-- The fifth argument is the checker. -/
  checkerArg : u.regs 8 = R.checker
  /-- The sixth argument is the status pointer. -/
  errArg : u.regs 9 = R.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k : Nat} {u : State}
  {post : State → Prop}

/-- The variables of the first call. -/
def startCells (R : VerifyCall) : List (Word × Nat × Word) := (56#64, 8, R.lock) :: R.cells

/-- What the first part of the function changes. -/
def startRanges (R : VerifyCall) : List (Word × Nat) :=
  (R.err, 4) :: spots R.sp [(0#64, 760), (18446744073709551592#64, 16)]

/-- They are in the range of the function. -/
private theorem startInside : ∀ r ∈ startRanges R, ∃ q ∈ R.ranges, Part r q := by
  simp only [startRanges, List.forall_mem_cons]
  refine ⟨⟨(R.err, 4), by simp [VerifyCall.ranges], .refl⟩, fun r mem =>
    ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) r mem⟩⟩

/-- An empty stack. -/
private theorem emptyStack {vec : Word} (first : readLE m vec 8 = 0)
    (last : readLE m (vec + 8#64) 8 = 0) (stop : readLE m (vec + 16#64) 8 = 0) :
    StackVector m vec 0 0 [] :=
  ⟨first, last, stop, le_rfl, by decide, by decide, fun i lt => absurd lt (Nat.not_lt_zero _)⟩

/-- From the entry to the first EvalScript call. -/
theorem enterCall (fixed : VerifyFixed p H lib S base u.mem fs R)
    (entry : VerifyEntry p H S base fs R mine k u) (free : R.flags &&& 32#64 = 0)
    (next : ∀ v, v.pc = evalEntry → v.regs 4 = R.sp + 18446744073709551592#64 → v.fsBase = fs →
      v.directionFlag = false → v.regs 5 = R.sp + 752#64 → v.regs 15 = R.err →
      CallRegs R.sp R.sig R.checker R.flags (R.sp + 304#64) v →
      Cells v.mem R.sp [(18446744073709551600#64, 8, R.err),
        (18446744073709551592#64, 8, verifyEntry + 324)] →
      VerifyStage H S base u.mem R mine k v.mem (startCells R) 0 0 [] 0 0 [] [] →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have work := entry.work
  have insideS : ∀ r ∈ startRanges R, Part r S := fun r mem => by
    obtain ⟨q, own, part⟩ := startInside r mem
    simp only [VerifyCall.ranges, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl
    · exact part.trans fixed.frame.inside
    · exact part.trans fixed.errInside
  have after {heap : Memory} (keep : Changes (startRanges R) u.mem heap) :
      HeapWork H S base heap mine k :=
    work.changes keep fun r mem => ⟨S, List.mem_cons_self, insideS r mem⟩
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, tls, df, saved, link, a7, a6, a2, a1, a8, a9, -⟩ := entry
  dsimp only at *
  subst pcE tls
  rw [calleeSaved_all] at saved
  obtain ⟨g3, g5, g12, g13, g14, g15⟩ := saved
  obtain ⟨-, a, path, pcA, tlsA, a4, a5, a15, keep, cells⟩ := enterSave (r := r) (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses work) room top fixed.ses.tls
    (fixed.frame.guard fixed.ses) ((fixed.ses.canary work).trans fixed.guard) link
  have keep1 : Changes (startRanges R) m a.mem := keep.mono fun r mem => by
    simp only [spots, List.map_cons, List.map_nil, List.mem_singleton] at mem
    simp [startRanges, spots, mem]
  have cells1 : Cells a.mem R.sp ((56#64, 8, R.lock) :: R.exits ++ [(64#64, 8, R.checker),
      (72#64, 8, R.sig), (80#64, 8, R.witness), (88#64, 4, R.flags)]) := by
    simp only [Cells, openedCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true, a7, a6, a2, a1, a8, g3, g5, g12, g13, g14, g15] at cells
    obtain ⟨c72, c56, c80, c88, c64, c696, c712, c720, c728, c736, c744, c752, c760⟩ := cells
    simp only [Cells, VerifyCall.exits, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨c56, c696, c712, c720, c728, c736, c744, c752, c760, c64, c72, c80, c88⟩
  have ready : readLE a.mem witnessGuard 1 = 1 := by
    refine (keep1.read (Clear.apart (r := (witnessGuard, 1)) fun q mem => ?_)).trans fixed.static
    obtain ⟨b, own, part⟩ := startInside q mem
    exact (fixed.staticClear b own).mono part
  have dfA := path.direction.trans df
  refine .code path ?_
  obtain ⟨pcU, g, f1, m1, fs1⟩ := a
  dsimp only at *
  subst pcA tlsA
  have wit : readLE m1 (R.sp + 80#64) 8 = R.witness := cells1 (80#64, 8, R.witness) (by simp)
  obtain ⟨-, b, path, pcB, tlsB, b4, b5, b15, memB⟩ := enterWitness (r := g) (f := f1)
    (fs := fs1) (fixed.linked.work fixed.ses (after keep1)) room a5 (a15.trans a9) ready
    fixed.staticRead wit fixed.witnessSome fixed.errOwn fixed.errSome
  rw [store_same wit] at memB
  have stored : Changes [(R.err, 4)] m1 b.mem := memB ▸ storeLE_changes
  have keep2 : Changes (startRanges R) m b.mem :=
    keep1.trans (stored.mono fun r mem => by simp_all [startRanges])
  have cells2 := cells1.changes stored (fixed.errSlots (by
    simp only [cellSlots, VerifyCall.exits, List.map_cons, List.map_append, List.map_nil]
    decide))
  have dfB := path.direction.trans dfA
  refine .code path ?_
  obtain ⟨pcU, g2, f2, m2, fs2⟩ := b
  dsimp only at *
  subst pcB tlsB
  clear memB
  obtain ⟨-, c, path, pcC, tlsC, c4, c5, c15, args, keep, cells3⟩ := enterFirst (r := g2)
    (f := f2) (fs := fs2) (sig := R.sig) (checker := R.checker) (flags := R.flags)
    (fixed.linked.work fixed.ses (after keep2)) room (b4.trans a4) b5 b15
    (fun v mem => cells2 v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp)) free
  have keep3 : Changes (startRanges R) m c.mem :=
    keep2.trans ((StackBlock.spots_cover keep (by decide)).mono fun r mem =>
      List.mem_cons_of_mem _ mem)
  have cells4 := cells2.changes keep (spots_apart (by
    simp only [cellSlots, VerifyCall.exits, List.map_cons, List.map_append, List.map_nil]
    decide))
  have owned : ∀ r ∈ startRanges R, H.Owned m r.1 r.2 := fun r mem =>
    work.owned ⟨S, List.mem_cons_self, insideS r mem⟩
  simp only [Cells, firstCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells3
  obtain ⟨c48, c112, c120, c128, c144, c152, c160, ce, cr⟩ := cells3
  refine .code path (next c pcC c4 tlsC (path.direction.trans dfB) c5 c15 args ?_ ?_)
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨ce, cr⟩
  · refine ⟨?_, emptyStack c112 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using c120)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using c128), emptyStack c144
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using c152)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using c160), by simp, by simp,
      after keep3, ⟨[], HeapTrail.start.changes keep3 owned fun q mem => ?_, by
        simp [verifyBlocks, stackBlocks, rowBlocks, scriptBlocks]⟩⟩
    · intro v mem
      simp only [startCells, VerifyCall.cells, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at mem
      rcases mem with rfl | mem | rfl | rfl | rfl | rfl | rfl
      · exact cells4 _ (by simp)
      · exact cells4 _ (by simp [mem])
      · exact c48
      all_goals exact cells4 _ (by simp)
    · obtain ⟨b, own, part⟩ := startInside q mem
      exact ⟨b, List.mem_append_left _ own, part⟩

end BtcLean.Impl.ISA.X86.ScriptHash
