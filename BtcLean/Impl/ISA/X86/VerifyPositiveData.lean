import BtcLean.Impl.ISA.X86.VerifyShort
import BtcLean.Impl.ISA.X86.VerifyPositive

/-!
  # The x86-64 verifier frame across the locking script

  The interpreter writes its stack, one vector header and the execution
  outputs. The allocator must preserve the verifier's live bytes outside
  the helper frames. These conditions leave the selected witness, saved
  flags and caller slots in place for the final decision.

  Checked claims:
  * Protected reads and the saved slots survive either interpreter call.
  * The positive interpreter result supplies one element, its capacity
    and a fresh vector disjoint from both the frame and status.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core
open Eval.Numeric (Success Effects owned)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory}
  {base sp low fs canary err fresh buf a : Word} {n j : Nat}
  {live : Word → Prop} {s t : State}

/-- A live read outside the helper frame and the verifier's outputs. -/
def Protected (live : Word → Prop) (low sp err a : Word) (n : Nat) : Prop :=
  Span live a n ∧ DisjointRead low 136 a n ∧ Outside sp err a n

/-- Any field of a protected range is protected. -/
theorem Protected.field (safe : Protected live low sp err a n) (i j : Nat) (hi : i + j ≤ n) :
    Protected live low sp err (a + BitVec.ofNat 64 i) j :=
  ⟨safe.1.field i j hi, safe.2.1.field i j hi, safe.2.2.1.field i j hi,
    fun nz => (safe.2.2.2 nz).field i j hi⟩

/-- At either call the stack object and the two execution data stores
lie within the verifier's stack. All other live caller reads survive. -/
theorem callRead {link script obj : Word} (call : EvalCall base sp fs r link script obj s)
    (record : Object obj)
    (effects : Effects live s.regs low sp (r 9) s.mem heap)
    (safe : Protected live low sp (r 9) a j) : readLE heap a j = readLE s.mem a j := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, data, _⟩ := call
  rw [effects _ _ safe.1 safe.2.1 (stackPrefix safe.2.2.1 (by decide)) (by
    rw [dst]
    exact safe.2.2.1.storeField 1984 24 (by decide)), data]
  exact Eval.result_read _ (outside_outputs safe.2.2 record)

/-- In the locking call the stack object and the two execution data stores
lie within the verifier's stack. All other live caller reads survive. -/
theorem lockingRead (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (effects : Effects live s.regs low sp (r 9) s.mem heap)
    (safe : Protected live low sp (r 9) a j) : readLE heap a j = readLE s.mem a j :=
  callRead call (.inr rfl) effects safe

/-- The locking call preserves the saved flags, witness and backup,
and the six caller saves and canary above the execution data. -/
def Fixed (m heap : Memory) (sp : Word) : Prop :=
  ∀ (off : Word) (j : Nat), 1872 ≤ off.toNat → off.toNat + j ≤ 2632 →
    (off.toNat + j ≤ 1984 ∨ 2008 ≤ off.toNat) →
    (off.toNat + j ≤ 2304 ∨ 2344 ≤ off.toNat) →
      readLE heap (sp + off) j = readLE m (sp + off) j

/-- The protected part of the verifier frame is disjoint from the
helper, interpreter, vector header and execution data writes. -/
theorem callFixed {link script record : Word}
    (call : EvalCall base sp fs r link script record s) (used : Object record)
    (effects : Effects live s.regs low sp (r 9) s.mem heap)
    (status : Status p sp (r 9)) (depth : sp = low + 136)
    (frame : Span live sp 2640) :
    ∀ (off : Word) (j : Nat), 1872 ≤ off.toNat → off.toNat + j ≤ 2632 →
      (off.toNat + j ≤ 1984 ∨ 2008 ≤ off.toNat) →
      (off.toNat + j ≤ record.toNat ∨ record.toNat + 40 ≤ off.toNat) →
        readLE heap (sp + off) j = readLE s.mem (sp + off) j := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, _, data, _⟩ := call
  intro off j lo hi obj outside
  have span : Span live (sp + off) j := by simpa using frame.field off.toNat j (by omega)
  have child : DisjointRead sp 1848 (sp + off) j := by
    intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have gap : DisjointRead low 136 (sp + off) j := by
    intro i hi
    rw [depth, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 136 ≤ (136 + (off.toNat + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have vec : DisjointRead (s.regs 7) 24 (sp + off) j := by
    rw [dst]
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 24 ≤ (2 ^ 64 - 1984 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  rw [effects _ _ span gap child vec, data]
  apply Eval.result_read
  refine ⟨?_, ?_, fun nz => by simpa using (status nz).2.field off.toNat j hi⟩
  all_goals
    have range : record.toNat + 40 ≤ 2632 := by rcases used with rfl | rfl <;> decide
    rw [BitVec.add_assoc]
    apply DisjointRead.atOffsets
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (36 : Word).toNat = 36 by rfl,
      show (33 : Word).toNat = 33 by rfl]
    omega

/-- On the locking call the interpreter preserves live slots outside
its stack, stack vector and second execution data record. -/
theorem lockingFixed (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (effects : Effects live s.regs low sp (r 9) s.mem heap)
    (status : Status p sp (r 9)) (depth : sp = low + 136)
    (frame : Span live sp 2640) : Fixed s.mem heap sp :=
  callFixed call (.inr rfl) effects status depth frame

/-- The caller's saved registers and canary are in fixed slots. -/
theorem Fixed.saved (h : Fixed m heap sp) (old : Saved m sp canary r) :
    Saved heap sp canary r := by
  unfold Fixed at h
  simp (disch := decide) only [Saved, h]
  exact old

/-- The copied stack remains unallocated across the locking call. -/
theorem Fixed.backup (h : Fixed m heap sp) (old : Backup m sp) : Backup heap sp := by
  unfold Fixed at h
  simp (disch := decide) only [Backup, h]
  exact old

/-- The new element and its payload are separate, and the verifier's
live stack and error output cannot alias the new element. -/
theorem positiveApart (alloc : StackMove.Allocation (owned live buf) p fresh)
    (frame : Span live sp 2640) (slot : err ≠ 0 → Span live err 4) :
    Outside sp err fresh 24 ∧ DisjointRead fresh 24 buf 1 := by
  have extend : ∀ x, live x → owned live buf x := fun _ h => .inl h
  exact ⟨⟨by simpa using (alloc.apart ((frame.mono extend).field 0 2632 (by decide))).flip,
    fun nz => (alloc.apart ((slot nz).mono extend)).flip⟩, alloc.apart (Eval.Numeric.own ..)⟩

/-- The interpreter's output headers supply the exact arguments for both
sized deletes. The payload has capacity one and the stack has capacity 24. -/
theorem positiveElement (call : EvalCall base sp fs r 523 (r 6) 2304 s)
    (done : Success p live s.regs s.mem low sp fs (r 9) (base + 523) n buf fresh t) :
    OneItem p t.mem sp fresh buf 1 := by
  obtain ⟨_, _, _, _, _, dst, _⟩ := call
  obtain ⟨_, _, _, _, _, alloc, header, item, _⟩ := done
  rw [dst] at header
  exact ⟨alloc.1.1, alloc.1.2.1, singleLimit header, item.1.1, item.1.2.2⟩

/-- The executable prefix used for the verdict includes the whole
stack scan and both of its continuations. -/
theorem truthPrefix (text : TemplateText p m sp base verdictCode)
    (reserve : Span live base verdictCode.size) :
    Mapped base truthCode m ∧ UserSpan p.executable base truthCode.size ∧
      Span live base truthCode.size := by
  have fits : 0 + 960 ≤ verdictCode.size := by decide +kernel
  have eq : region verdictCode 0 960 = truthCode := by
    rw [verdictCode_eq, truthCode_eq]
    simp only [region, List.toList_toArray, List.drop_zero, List.take_take]
    rfl
  have bytes := region_mapped text.1 0 960
  have fetch := region_span text.2.1 fits
  have keep := region_span reserve fits
  rw [eq, BitVec.add_zero] at bytes fetch keep
  exact ⟨bytes, fetch, keep⟩

end BtcLean.Impl.ISA.X86.Verify
