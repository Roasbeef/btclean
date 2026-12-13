import BtcLean.Impl.ISA.RV64.EvalPositive
import BtcLean.Impl.ISA.Spend.Constants

/-!
  # The linked RV64 interpreter on one positive constant

  Start at EvalScript with one opcode byte and a null stack header.
  All intermediate facts about the opcode and cursor follow from the
  initial program. Only the two reached allocations need responses.

  Checked claims:
  * Any checked prefix reaching a final positive constant with the
    original stack and frame can use the same return proof.
  * Each OP_1 through OP_16 runs through the linked reader, dispatcher,
    serializer, stack insertion, limit check and final return.
  * The caller gets success and a single element containing exactly the
    encoded number. Other live reads outside the frames and stack object
    see only the specified execution data and status writes.
  * The resulting stack agrees with the independent base evaluator.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r regs : Nat → Word}
  {m heap out : Memory} {base low sp guard canary data stop buf fresh a : Word}
  {n k : Nat} {op : UInt8} {response : State → Option State}

/-- At the two reached allocator requests the runtime returns fresh
storage. The first call protects the full serializer frame. The second
protects the shorter insertion frame and the newly allocated byte. -/
def Allocations (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low : Word) (s : State) : Prop :=
  Number.Runtime p (serializerLive live low) response (base + 1318 + -0x732) low s ∧
  ∀ buf t, ViaNew p live response (base + 1318 + 0x20f198) (base + 1318 + -0x732 + 192)
    low 1 buf s t → Number.Allocation live p buf →
    t.pc = base + 1318 + -0x1a28 → t.regs 1 = base + 1318 + 122 →
    t.regs 2 = low + 144 → t.regs 10 = s.regs 10 → t.regs 11 = low + 144 + 360 →
    StackMove.Runtime p (owned live buf) response (base + 1318 + -0x1a28) (low + 32) t

/-- The caller's live reads outside the two frames and the stack header
agree with the execution data and status writes on success. -/
def Effects (live : Word → Prop) (r : Nat → Word) (low sp : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead low 144 a n → DisjointRead sp 1744 a n →
    DisjointRead (r 10) 24 a n → readLE out a n = readLE (result r m) a n

/-- Applying the same optional success write to equal bytes preserves the read. -/
theorem sameClear (h : ∀ i, i < k → out (a + BitVec.ofNat 64 i) =
    pending r m (a + BitVec.ofNat 64 i)) :
    readLE (clearError (r 16) out) a k = readLE (result r m) a k := by
  change _ = readLE (clearError (r 16) (pending r m)) a k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, ih (fun i hi => h i (by omega))]
    by_cases nz : r 16 = 0 <;> simp only [clearError, nz, ↓reduceIte, storeLE, h k (by omega)]

/-- Across the prefix and both allocations all other live reads see
exactly the external initialization and optional success code. -/
theorem effects (top : sp = low + 144) (prefixRun : AfterRead r m heap sp)
    (keep : Preserved live low (sp + 360) (r 10) heap out) :
    Effects live r low sp m (clearError (r 16) out) := by
  intro a k region below parent header
  have child : DisjointRead (sp + -112) 112 a k := by
    rw [readerBase top]
    exact below.storeField 32 112 (by decide)
  have slot := parent.storeField 360 24 (by decide)
  apply sameClear
  intro i hi
  have fits : i + 1 ≤ k := by omega
  have same := (keep _ _ ⟨region.field i 1 fits, below.field i 1 fits, slot.field i 1 fits⟩
    (header.field i 1 fits)).trans (prefixRun _ _ (child.field i 1 fits) (parent.field i 1 fits))
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- A successful interpreter return with one freshly allocated stack
element holding the exact Script number encoding. -/
def Success (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp : Word) (n : Nat) (buf fresh : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
  Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Effects live r low sp m t.mem

/-- A checked prefix ending in a positive constant with the cursor
at the script end returns to the caller with a single encoded item. -/
theorem finishPositive {position count : Nat}
    (prefixRun : CheckedArrives p ⟨base, r, m⟩ (fun t =>
      DecodedAt base sp data stop position count op r t ∧ AfterRead r m t.mem sp ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r))
    (endPtr : data + 1 = stop)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low guard canary n)
    (runtime : Allocations p live response base low ⟨base, r, m⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Success p live r m low sp n buf fresh after := by
  obtain ⟨⟨pc, rs, mem⟩, run, ⟨site, ⟨top, gp, tp, stack, _, err⟩, ok, ver, _, active, last, _,
      depth, _, _, cursor, code, _, noData, _⟩, frame, saved, exit⟩ :=
    prefixRun
  dsimp only at site top gp tp stack err ok ver active last depth cursor code noData frame exit
  subst pc
  obtain ⟨table, number, move, empty⟩ := env.afterRead run frame exit top stack
  have atEnd := cursor.trans (endPtr.trans last.symm)
  have start : sp = low + 144 := env.number.stack
  have current := top.trans start
  have first : FirstRuntime p (serializerLive live low) response (base + 1318) low rs mem
      (base + 400) := by
    intro args path _ _ _ s afterCall
    exact runtime.1 s ((run.trans path).trans afterCall)
  have second : SecondRuntime p live response (base + 1318) low rs mem (base + 400) := by
    intro byte args state path fresh link caller dst src
    exact runtime.2 byte _ (path.prepend run) fresh rfl link (caller.trans current)
      (dst.trans stack) (src.trans (congrArg (· + 360) current))
  rw [opcode] at code
  have result := returns_afterRead pos bound (regs := rs)
    (top.symm ▸ exit) (by rw [top, stack]; exact env.reserved) gp tp err
    (by rw [top]; exact atEnd) (by rw [top]; exact depth) ok ver active
    (by rw [top]; exact code)
    (by rw [top]; rw [BitVec.add_assoc] at noData; exact noData)
    table env.read number (by rw [top, stack]; exact env.safe) move empty first second
  obtain ⟨before, after, byte, item, path, ret, step, addr, restored, success,
    allocated, ownedItem, header, holds, out, keep, final⟩ := result
  rw [stack] at header
  rw [top, stack] at keep
  refine ⟨before, after, byte, item, path.prepend run, ret, step,
    addr, restored, success, allocated, ownedItem, header, holds, ?_⟩
  rw [final]
  exact effects start frame keep

/-- On a single positive small-integer opcode with an unallocated
stack, the linked interpreter returns true to its original caller with
one encoded item. The only external requests allocate one and 24 bytes. -/
theorem returns_positive (prog : Program p m base sp guard canary r data stop [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low guard canary n)
    (runtime : Allocations p live response base low ⟨base, r, m⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Success p live r m low sp n buf fresh after := by
  have endPtr : data + 1 = stop := by
    have distance := prog.view.distance
    change stop - data = 1 at distance
    rw [← distance, BitVec.add_comm, BitVec.sub_add_cancel]
  exact finishPositive (position := 0) (count := 0)
    (firstToken prog (by simp) (.inr (by omega))) endPtr pos bound opcode env runtime

/-- The stack produced by the linked interpreter agrees with the
independent base-version evaluator for every checker and flag set. -/
theorem Success.refines {t : State} (ok : Success p live r m low sp n buf fresh t)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    ∃ item, Script.eval flags .base checker 0 [op] [] = .ok [item] ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh buf (buf + 1) item := by
  obtain ⟨_, _, _, _, _, header, holds, _⟩ := ok
  exact ⟨_, Spend.eval_positive flags checker pos bound opcode, header, holds⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
