import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SpendImages

/-!
  # The Go byte-slice allocation called from RV64 code

  runtime.makeslice returns a fresh buffer. Its own instructions stay outside
  the proof. The caller names the bytes that it owns and the bytes that must
  survive the call. The two sets differ by the unused stack below the caller,
  where the runtime may write.

  Checked claims:
  * A library that serves the allocation leads from the call to the return
    with a buffer that contains no owned byte.
  * For any free range a library with this service exists, so the contract is
    not vacuous.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of an allocation of bytes at one call site. -/
structure SliceCall (p : Permissions) (link : Word) (cap : Nat) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem
  /-- This call site made the call. -/
  back : s.regs 1 = link
  /-- The element type is the linked descriptor of the byte type. -/
  type : s.regs 10 = btcdRV64ByteTypeBase ∧ Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size
  /-- The slice starts empty. -/
  empty : s.regs 11 = 0
  /-- The requested capacity. -/
  size : s.regs 12 = word cap

/-- The return of the allocation. Only the stack pointer and the goroutine
register are known to survive. -/
structure SliceReply (p : Permissions) (own keep : Word → Prop) (cap : Nat) (s t : State) :
    Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) cap
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) cap
  /-- The buffer contains no owned byte. -/
  fresh : ∀ i, i < cap → ¬own (t.regs 10 + BitVec.ofNat 64 i)
  /-- The protected bytes are unchanged. -/
  kept : ∀ x, keep x → t.mem x = s.mem x

/-- The library serves the allocation of one call site for an owner of these
bytes. -/
structure Allocates (p : Permissions) (lib : Library) (own keep : Word → Prop) (link : Word)
    (cap : Nat) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, SliceCall p link cap s → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, SliceCall p link cap s → ∃ t, lib.reply s t
  /-- Every reply returns a fresh buffer. -/
  effect : ∀ s t, SliceCall p link cap s → lib.reply s t → SliceReply p own keep cap s t

variable {p : Permissions} {lib : Library} {post : State → Prop} {s : State}
  {own keep : Word → Prop} {link a b : Word} {cap n k : Nat} {m heap : Memory}

/-- A run continues from every return of the allocation. -/
theorem Allocates.run (h : Allocates p lib own keep link cap) (call : SliceCall p link cap s)
    (next : ∀ t, SliceReply p own keep cap s t → Served p lib post t) : Served p lib post s :=
  .call (h.ready s call) (h.some s call) fun t reply => next t (h.effect s t call reply)

/-- A fresh range lies outside every owned range. -/
theorem fresh_apart (fresh : ∀ i, i < n → ¬own (a + BitVec.ofNat 64 i)) (owned : Span own b k) :
    DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := fresh _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a, BitVec.sub_add_cancel] at bad
  exact bad (owned.2 i hi)

/-- A read of protected bytes keeps its value. -/
theorem read_kept (kept : ∀ x, keep x → heap x = m x) (span : Span keep a n) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩]
    exact congrArg (fun b : BitVec 8 => readLE m a n ||| (b.zeroExtend 64 <<< (8 * n)))
      (kept _ (span.2 n (Nat.lt_succ_self n)))

/-- The library that returns one given buffer. -/
def sliceLibrary (p : Permissions) (own keep : Word → Prop) (link : Word) (cap : Nat) :
    Library where
  ready := SliceCall p link cap
  reply := SliceReply p own keep cap

/-- The contract holds for every owner that leaves some buffer free. -/
theorem sliceLibrary_allocates (read : Span p.readable a cap) (write : Span p.writable a cap)
    (fresh : ∀ i, i < cap → ¬own (a + BitVec.ofNat 64 i)) :
    Allocates p (sliceLibrary p own keep link cap) own keep link cap where
  ready _ call := call
  some s _ := ⟨⟨s.regs 1, fun j => if j = 10 then a else s.regs j, s.mem⟩,
    rfl, rfl, rfl, read, write, fresh, fun _ _ => rfl⟩
  effect _ _ _ reply := reply

end BtcLean.Impl.ISA.RV64
