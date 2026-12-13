import BtcLean.Impl.ISA.X86.EvalPositive
import BtcLean.Impl.ISA.Spend.Constants

/-!
  # The linked x86-64 interpreter on one positive constant

  Start at EvalScript with one opcode byte and a null stack header.
  All intermediate facts about the opcode and cursor follow from the
  initial program. Only the two reached allocations need responses.

  Checked claims:
  * Each OP_1 through OP_16 runs through the linked reader, dispatcher,
    serializer, stack insertion, limit check and final return.
  * The caller gets success and a single element containing exactly the
    encoded number. Other live reads outside the frames and stack object
    see only the specified execution data and status writes.
  * The resulting stack agrees with the independent base evaluator.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word} {f : Flags}
  {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh a : Word}
  {n k : Nat} {op : UInt8} {response : State → Option State}

/-- The two contracts cover only requests reached by checked execution.
The second allocation must preserve the byte returned by the first. -/
def Allocations (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low : Word) (s : State) : Prop :=
  Number.Runtime p (serializerLive live low) response (base + 1094 + -0x726) low s ∧
  SecondRuntime p live response (base + 1094) low s

/-- Live reads outside the two frames and the Script stack header
agree with the execution data and status writes on success. -/
def Effects (live : Word → Prop) (r : Nat → Word) (low sp err : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead low 136 a n → DisjointRead sp 1848 a n →
    DisjointRead (r 7) 24 a n → readLE out a n = readLE (result err (r 9) m) a n

/-- Applying the optional success write to equal bytes preserves the read. -/
theorem sameClear (h : ∀ i, i < k → out (a + BitVec.ofNat 64 i) =
    pending err data m (a + BitVec.ofNat 64 i)) :
    readLE (reportSuccess out err) a k = readLE (result err data m) a k := by
  change _ = readLE (reportSuccess (pending err data m) err) a k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, ih (fun i hi => h i (by omega))]
    by_cases nz : err = 0 <;> simp only [reportSuccess, nz, ↓reduceIte, storeLE, h k (by omega)]

/-- The reader, two allocations, position increment and final success
write preserve all other live caller reads. -/
theorem effects (top : sp = low + 136) (prefixRun : AfterRead r m heap sp err)
    (keep : Preserved live low sp (r 7) heap out) :
    Effects live r low sp err m (reportSuccess (increment out sp) err) := by
  intro a k region below parent header
  have child := childGap top below
  have slot := parent.storeField 352 24 (by decide)
  apply sameClear
  intro i hi
  have fits : i + 1 ≤ k := by omega
  have away := parent.field i 1 fits
  have same := (keep _ _ ⟨region.field i 1 fits, below.field i 1 fits, slot.field i 1 fits⟩
    (header.field i 1 fits)).trans (prefixRun _ _ (child.field i 1 fits) away)
  have eq : readLE (increment out sp) (a + BitVec.ofNat 64 i) 1 =
      readLE (pending err (r 9) m) (a + BitVec.ofNat 64 i) 1 :=
    ((away.storeField 108 4 (by decide)).read_store _ _).trans same
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A successful interpreter return with one freshly allocated stack
element holding the exact Script number encoding. -/
def Success (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret : Word) (n : Nat) (buf fresh : Word) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
  Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Effects live r low sp err m t.mem

/-- On a single positive small-integer opcode with an unallocated
stack, the linked interpreter returns true to its original caller with
one encoded item. The only external requests allocate one and 24 bytes. -/
theorem returns_positive (prog : Program p m base sp fs err canary ret r data stop [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low fs err canary n)
    (runtime : Allocations p live response base low ⟨base, r, f, m, fs⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧
      Success p live r m low sp fs err ret n buf fresh after := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, run, ⟨site, tls, ⟨top, bp, _⟩, ok, cursor, code,
      ⟨_, noData, _⟩, depth, active, _, last, stack, ver, _⟩, frame, exit⟩ :=
    firstToken (f := f) prog (by simp) (.inr (by omega))
  dsimp only at site tls top bp ok cursor code noData depth active last stack ver frame exit
  subst pc seg
  obtain ⟨table, number, move, empty⟩ := env.afterRead run frame prog.caller.2.2.1 exit.safe
  have endPtr : data + 1 = stop := by
    have distance := prog.view.distance
    change stop - data = 1 at distance
    rw [← distance, BitVec.add_comm, BitVec.sub_add_cancel]
  have atEnd := cursor.trans (endPtr.trans last.symm)
  rw [opcode] at code
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at noData
  obtain ⟨before, after, byte, item, path, dec, step, addr, thread, restored, success,
      allocated, ownedItem, header, holds, out, keep, final⟩ :=
    returns_afterRead (f := flags) (response := response) pos bound exit env.reserved
      top bp atEnd depth ok ver active code noData table env.read env.depth env.write number
      env.safe move empty stack (fun s path => runtime.1 s (run.trans path))
      (fun b s via => runtime.2 b s (via.prepend run))
  refine ⟨before, after, byte, item, path.prepend run, dec, step,
    addr, thread, restored, success, allocated, ownedItem, header, holds, ?_⟩
  rw [final]
  exact effects env.depth frame keep

/-- The stack produced by the linked interpreter agrees with the
independent base-version evaluator for every checker and flag set. -/
theorem Success.refines {t : State} (ok : Success p live r m low sp fs err ret n buf fresh t)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    ∃ item, Script.eval flags .base checker 0 [op] [] = .ok [item] ∧
      Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh buf (buf + 1) item := by
  obtain ⟨_, _, _, _, _, _, header, holds, _⟩ := ok
  exact ⟨_, Spend.eval_positive flags checker pos bound opcode, header, holds⟩

end BtcLean.Impl.ISA.X86.Eval.Numeric
