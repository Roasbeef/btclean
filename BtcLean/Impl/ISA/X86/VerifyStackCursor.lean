import BtcLean.Impl.ISA.X86.VerifyPairStorage
import BtcLean.Impl.ISA.Core.StackItemsAppend

/-!
  # The x86-64 verifier's next vector

  The cursor starts at the array base. Each delete leaves the
  address of the released header in R14. Adding one slot either
  selects another header or reaches the end of the occupied prefix.

  Checked claims:
  * The cursor and suffix determine a fixed stopping address.
  * A nonempty suffix has a readable first vector before that address.
  * A checked back edge reads the next nonnull payload pointer.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {rest : Items} {bytes : List UInt8}

/-- The end of the occupied prefix follows the remaining vector headers. -/
def stackEnd (slot : Word) (items : Items) : Word :=
  slot + word (24 * items.length)

/-- Advancing one vector leaves the stopping address unchanged. -/
theorem stackEnd_cons (slot : Word) (item : Word × List UInt8) (rest : Items) :
    stackEnd slot (item :: rest) = stackEnd (slot + 24) rest := by
  rw [stackEnd, stackEnd, List.length_cons, Nat.mul_succ, Nat.add_comm, word, word,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- The remaining items have exact headers and nonempty user allocations.
Neither the array nor the payloads alias the spill and pushed link. -/
structure Pending (p : Permissions) (keep : Word → Prop) (sp : Word) (m : Memory)
    (slot : Word) (items : Items) : Prop where
  /-- Every payload is disjoint from the caller, the array and later payloads. -/
  owned : Owned keep (fun a => a.toNat < 2 ^ 47 ∧ p.readable a)
    (fun a => a.toNat < 2 ^ 47 ∧ p.writable a) items
  /-- The remaining headers and payloads represent the given suffix. -/
  entries : Contents m slot items
  /-- The machine can represent the stopping address. -/
  fits : slot.toNat + 24 * items.length < 2 ^ 64
  /-- Every remaining header is readable. -/
  read : UserSpan p.readable slot (24 * items.length)
  /-- Runtime responses retain the headers. -/
  held : Span keep slot (24 * items.length)
  /-- The link and the caller's spills do not overwrite the array. -/
  apart : DisjointRead (sp + 1864#64) 104 slot (24 * items.length)
  /-- The same writes preserve the payloads. -/
  separate : ∀ a data, (a, data) ∈ items → DisjointRead (sp + 1864#64) 104 a data.length

/-- A nonempty suffix starts strictly before the stopping cursor
and has a readable 24-byte header. -/
theorem Pending.access (h : Pending p keep sp m slot ((ptr, bytes) :: rest)) :
    UserSpan p.readable slot 24 ∧ slot ≠ stackEnd slot ((ptr, bytes) :: rest) := by
  have span := h.read
  have fit := h.fits
  rw [List.length_cons] at span fit
  refine ⟨by simpa using span.field 0 24 (by omega), ?_⟩
  intro eq
  have same := congrArg BitVec.toNat eq
  have small : 24 * (rest.length + 1) < 2 ^ 64 := by omega
  rw [stackEnd, List.length_cons, BitVec.toNat_add, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fit] at same
  omega

/-- The checked load reaches the delete setup, retaining the outer
bounds, the verdict and the address of the current vector. -/
def SelectedPayload (base sp fs array stop slot ptr : Word) (ok : Bool)
    (m : Memory) (t : State) : Prop :=
  t.pc = base + 776 ∧ t.fsBase = fs ∧ t.mem = m ∧
    Leaving sp array stop ok t.regs ∧ t.regs 14 = slot ∧ t.regs 7 = ptr

/-- From the previous delete response, the checked increment and
loop branch select the first payload of the nonempty suffix. -/
theorem Pending.advance (h : Pending p keep sp t.mem (slot + 24) ((ptr, bytes) :: rest))
    (env : Cleanup p live base sp t.fsBase canary ret r t.mem)
    (pc : t.pc = base + 798)
    (leave : Leaving sp array (stackEnd (slot + 24) ((ptr, bytes) :: rest)) ok t.regs)
    (cursor : t.regs 14 = slot) :
    CheckedArrives p t (SelectedPayload base sp t.fsBase array
      (stackEnd (slot + 24) ((ptr, bytes) :: rest)) (slot + 24) ptr ok t.mem) := by
  obtain ⟨loc, regs, flags, heap, tls⟩ := t
  dsimp only at pc leave cursor env h
  subst loc
  have mapped := env.code.1
  have ex := env.code.2.1
  have last := leave.2.2.2.1
  have value := h.entries.head.1.1
  have nz := h.owned.head.2.1.1
  x86_block mapped
  rw [cursor, last, ite_eq_left (by simpa using h.access.2)]
  x86_block mapped
  simp only [VectorFrame.zeroAdd, VectorFrame.addZero, value, beq_iff_eq, ite_eq_right nz]
  exact ⟨by simpa using h.access.1.field 0 8 (by decide),
    (ex.2 776 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, leave, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify
