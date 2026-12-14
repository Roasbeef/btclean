import BtcLean.Impl.ISA.X86.VerifySavedContext

/-!
  # Both numeric stacks across an empty x86-64 locking script

  The locking interpreter writes two fields of its execution record
  and optionally reports success. Its empty program never changes
  the caller's main stack or the saved P2SH stack.

  Checked claims:
  * The verifier resumes at offset 523 with success in RAX.
  * Both numeric stacks, all caller saves, the selected witness and
    the P2SH bit survive the second interpreter call.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open Eval.Numeric (owned Success)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory}
  {bias base sp low fs canary buf src dst ptr err a : Word} {n k : Nat}
  {live outer read write : Word → Prop} {s t u v : State} {response : State → Option State}

/-- The source and saved stacks own separate one-byte payloads and
separate headers, with all preceding allocations still live. -/
def SavedStorage (p : Permissions) (live : Word → Prop) (buf src dst ptr : Word) : Prop :=
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p src ∧
    StackMove.Allocation (sourceLive live buf src) p dst ∧
    Number.Allocation (vectorLive live buf src dst) p ptr

/-- The numeric interpreter return and the two checked copy responses
supply all four fresh allocations. -/
theorem ViaCopies.storage (via : ViaCopies p live response base sp buf src dst ptr t u)
    (done : Success p live s.regs s.mem low sp fs err (base + 324) n buf src t) :
    SavedStorage p live buf src dst ptr := by
  obtain ⟨_, _, vec, _, _, byte⟩ := via
  obtain ⟨_, _, _, _, orig, item, _⟩ := done
  exact ⟨orig, item, vec.2, byte⟩

/-- Fresh storage cannot alias the live caller frame or its status
word when the allocation protects at least the original live set. -/
theorem savedOutside (frame : Span live sp 2640) (slot : err ≠ 0 → Span live err 4)
    (sub : ∀ x, live x → outer x) (fresh : Heap.Fresh outer read write 0 0 a k) :
    Outside sp err a k := by
  have region : Span live sp 2632 := by simpa using frame.field 0 2632 (by decide)
  exact ⟨(fresh.apart (region.mono sub)).flip, fun h => (fresh.apart ((slot h).mono sub)).flip⟩

private theorem number (keep : Preserved sp err m heap)
    (vec : Outside sp err src 24) (byte : Outside sp err buf 1)
    (pos : 0 < n) (bound : n ≤ 16)
    (item : Output.Holds m src buf (buf + 1) (Script.ScriptNum.encode n)) :
    Output.Holds heap src buf (buf + 1) (Script.ScriptNum.encode n) := by
  have len : (Script.ScriptNum.encode n).length = 1 := by
    interval_cases n <;> decide +kernel
  refine ⟨item.1.after fun i hi => keep _ _ (vec.field i 8 hi), ?_⟩
  exact fun i hi => (keep.byte byte (i := i) (by omega)).trans (item.2 i hi)

/-- The successful locking interpreter return restores the verifier
and preserves both numbers, the witness and all live external reads. -/
def SavedBack (live : Word → Prop) (base sp low fs canary : Word) (r : Nat → Word)
    (m : Memory) (buf src dst ptr : Word) (n : Nat) (v : State) : Prop :=
  v.pc = base + 523 ∧ v.fsBase = fs ∧ v.regs 4 = sp + 1856 ∧ v.regs 5 = sp + 2624 ∧
    v.regs 15 = r 9 ∧ v.regs 0 = 1 ∧ Saved v.mem sp canary r ∧ Inputs v.mem sp r ∧
    readLE v.mem (sp + 1952#64) 8 = witness base (r 2) ∧
    (readLE v.mem (sp + 1896#64) 4).truncate 32 = 1 ∧
    SavedNumber sp buf src dst ptr n v.mem ∧
    ∀ a k, Protected live low sp (r 9) a k → readLE v.mem a k = readLE m a k

/-- The empty locking script succeeds at the linked return and
preserves the numeric scriptSig stack and its deep copy. -/
theorem evaluateSavedEmpty
    (ctx : Context p v.mem bias sp fs (r 9) canary)
    (empty : EmptyScript p v.mem sp (r 9) (r 6))
    (pos : 0 < n) (bound : n ≤ 16) (frame : Span live sp 2640)
    (slot : r 9 ≠ 0 → Span live (r 9) 4) (alloc : SavedStorage p live buf src dst ptr)
    (start : SavedCall live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n v) :
    CheckedArrives p v (SavedBack live (bias + coreAMD64VerifyScriptBase) sp low fs canary
      r m buf src dst ptr n) := by
  obtain ⟨args, saved, inputs, witnessEq, bit, ⟨main, copy, front, back⟩, reads⟩ := start
  obtain ⟨valid, w, path, pc, thread, top, bp, status, ok, writes⟩ :=
    evaluateEmpty ctx args empty (.inr rfl) (by decide +kernel)
  have fixed := emptySlot ctx.status (.inr rfl) writes
  have same : Preserved sp (r 9) v.mem w.mem := by
    intro a k safe
    rw [writes _ _ (stackPrefix safe.1 (by decide))]
    exact Eval.result_read _ (outside_outputs safe (.inr rfl))
  obtain ⟨byte, item, vec, fresh⟩ := alloc
  refine ⟨valid, w, path, pc, thread, top, bp, status, ok, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, fun a k h => (same a k h.2.2).trans (reads a k h)⟩
  · simp (disch := decide) only [Saved, fixed]
    exact saved
  · simp (disch := decide) only [Inputs, fixed]
    exact inputs
  · rw [fixed _ _ (by decide) (by decide) (by decide)]
    exact witnessEq
  · rw [fixed _ _ (by decide) (by decide) (by decide)]
    exact bit
  · simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, fixed]
    simpa only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using main
  · simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, fixed]
    simpa only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using copy
  · exact number same (savedOutside frame slot (fun _ h => .inl h) item)
      (savedOutside frame slot (fun _ h => h) byte) pos bound front
  · exact number same (savedOutside frame slot (fun _ h => .inl (.inl h)) vec)
      (savedOutside frame slot (fun _ h => .inl (.inl (.inl h))) fresh) pos bound back

end BtcLean.Impl.ISA.X86.Verify
