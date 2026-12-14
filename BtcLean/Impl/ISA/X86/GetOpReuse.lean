import BtcLean.Impl.ISA.X86.GetOpCapacity
import BtcLean.Impl.ISA.X86.GetOpCopy
import BtcLean.Impl.ISA.Core.Filled
import BtcLean.Impl.ISA.Frame

/-!
  # Reusing the x86-64 reader's output allocation

  If the payload fits, the linked reader skips the allocator entirely.
  The copy and zero-length paths meet at the final cursor update.

  Checked claims:
  * The vector retains its allocation and contains exactly the copied bytes.
  * The reader recovers the cursor from the caller's iterator after the copy.
  * The zero-length case reaches the same update with an empty vector.
  * A supplied map checks the finish store and iterator reload.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {base vec src buf fs : Word} {w : Area} {m : Memory}
  {n cap : Nat} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Two consecutive paths compose with the same permission checks. -/
theorem continueWithAccess {mode : Option Permissions} {s : State} {mid post : State → Prop}
    (first : ArrivesWith mode s mid) (next : ∀ t, mid t → ArrivesWith mode t post) :
    ArrivesWith mode s post := by
  cases mode with
  | none =>
    obtain ⟨t, path, result⟩ := first
    obtain ⟨u, rest, done⟩ := next t result
    exact ⟨u, path.trans rest, done⟩
  | some p =>
    obtain ⟨pc, t, path, result⟩ := first
    obtain ⟨_, u, rest, done⟩ := next t result
    exact ⟨pc, u, path.trans rest, done⟩

/-- The linked code can now publish the new cursor and opcode. -/
def Reused (base vec src buf fs : Word) (w : Area) (m : Memory)
    (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.pc = base + 262 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧ s.regs 14 = word op.toNat ∧
    s.regs 15 = word n ∧ s.regs 13 = src ∧ Output.Filled m s.mem vec buf (buf + word cap) src n

/-- The selected path fills the existing allocation, updates the
finish pointer and recovers the cursor. A map checks all accesses. -/
theorem reuseWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (readable : Need mode (fun a => UserSpan a.readable src n ∧ UserSpan a.readable w.iter 8))
    (writable : Need mode (fun a => UserSpan a.writable buf n ∧ UserSpan a.writable (vec + 8) 8))
    (s : State) (selected : Selected base vec src buf fs w m op n cap s)
    (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead buf n base coreAMD64GetOp.size)
    (headerSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (apart : DisjointRead buf n src n) (protect : DisjointRead buf n vec 24)
    (iter : DisjointRead buf n w.iter 8) (cursor : DisjointRead vec 24 w.iter 8)
    (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (bound : n < 2 ^ 31) (fits : n ≤ cap) :
    ArrivesWith mode s (Reused base vec src buf fs w m op n cap) := by
  obtain ⟨pc, r, flags, mem, segment⟩ := s
  obtain ⟨memEq, held, seg, opcode, size, branch⟩ := selected
  dsimp only at memEq held seg opcode size branch
  subst mem segment
  rw [ite_eq_right (Nat.not_lt.mpr fits)] at branch
  by_cases empty : n = 0
  · rw [ite_eq_left empty] at branch
    subst n
    refine ArrivesWith.refl ?_ ⟨branch.1, held, rfl, opcode, size, branch.2, header.empty⟩
    intro a h
    dsimp only
    rw [branch.1]
    exact ((ex a h).2 262 (by decide +kernel)).1
  rw [ite_eq_right empty] at branch
  obtain ⟨start, source, dest, zero, limit⟩ := branch
  subst pc
  have path : ArrivesWith mode ⟨base + 640, r, flags, m, fs⟩ fun t =>
      t.pc = base + 657 ∧ Copy.Prefix m t.mem src buf n n ∧
      t.regs 0 = word n ∧ t.fsBase = fs ∧
      ∀ j, j ≠ 0 → j ≠ 2 → t.regs j = r j := by
    cases mode with
    | none => exact copyReuse flags image safe apart bound (by omega) source dest zero limit
    | some _ =>
      exact copyReuseWithAccess ex (fun a h => (readable a h).1) (fun a h => (writable a h).1)
        flags image safe apart bound (by omega) source dest zero limit
  apply continueWithAccess path
  rintro ⟨pc, a, f, heap, seg⟩ ⟨pcEq, copied, _, same, regs⟩
  dsimp only at pcEq copied same regs
  subst pc seg
  have hm := copied.1.mapped safe image
  have keep : HeldAt vec w a := by
    simp (disch := decide) only [HeldAt, regs]
    exact held
  have value := (regs 14 (by decide) (by decide)).trans opcode
  have length := (regs 15 (by decide) (by decide)).trans size
  have finish := (regs 9 (by decide) (by decide)).trans limit
  have still := (copied.1 _ _ iter).trans pos
  have data := (regs 1 (by decide) (by decide)).trans dest
  x86_block hm
  simp only [zeroAdd, addZero, data, finish]
  x86_block hm
  simp only [zeroAdd, keep.2.2.2]
  refine ⟨fun p h => (writable p h).2, ?_⟩
  have updated := mapped_store (off := 8) (n := 8) (v := buf + word n)
    headerSafe (by decide) hm
  x86_block updated 262
  have reload := ((cursor.storeField 8 8 (by decide)).read_store heap (buf + word n)).trans still
  simp only [zeroAdd, addZero, keep.2.1]
  refine ⟨fun p h => (readable p h).2, ?_⟩
  refine ArrivesWith.refl ?_ ⟨rfl, keep, rfl, value, length, reload, header.filled protect copied⟩
  exact fun p h => ((ex p h).2 262 (by decide +kernel)).1

/-- When the push fits the current allocation, the reader reaches the
cursor update with a filled vector, even for a push of zero bytes. -/
theorem reuse (s : State) (selected : Selected base vec src buf fs w m op n cap s)
    (image : Mapped base coreAMD64GetOp m)
    (safe : DisjointRead buf n base coreAMD64GetOp.size)
    (headerSafe : DisjointRead vec 24 base coreAMD64GetOp.size)
    (apart : DisjointRead buf n src n) (protect : DisjointRead buf n vec 24)
    (iter : DisjointRead buf n w.iter 8) (cursor : DisjointRead vec 24 w.iter 8)
    (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (bound : n < 2 ^ 31) (fits : n ≤ cap) :
    Arrives s (Reused base vec src buf fs w m op n cap) :=
  reuseWithAccess (mode := none) (by simp [Need]) (by simp [Need]) (by simp [Need])
    s selected image safe headerSafe apart protect iter cursor pos header bound fits

end BtcLean.Impl.ISA.X86.GetOp
