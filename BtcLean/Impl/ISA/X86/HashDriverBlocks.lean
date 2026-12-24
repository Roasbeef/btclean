import BtcLean.Impl.ISA.GoAssert
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # The blocks of DoubleHashRaw that depend on its caller on x86-64

  DoubleHashRaw looks up the writer table of its digest in the runtime's
  assertion cache, calls the closure it was given and returns to its caller.
  These blocks hold for every valid cache, every closure and every return
  address.

  Checked claims:
  * The lookup ends at the hit or at the runtime call for every valid cache.
  * The call passes the table and the digest to the code of the closure.
-/

namespace BtcLean.Impl.ISA.X86.HashDriver

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {m : Memory} {r : Nat → Word} {f : Flags}
  {fs k code closure t sp : Word} {n : Nat} {s : State}

/-- The code of the routine. -/
local notation "here" => btcdAMD64DoubleHashRawBase

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The driver loads the cache, its mask and the type hash. -/
theorem loadMask (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size)
    (cell : UserSpan p.readable btcdAMD64WriterAssertBase 8)
    (mask : UserSpan p.readable (readLE m btcdAMD64WriterAssertBase 8) 8)
    (hash : UserSpan p.readable (btcdAMD64HashITabBase + 16) 4) :
    CheckedArrives p ⟨here + 69, r, f, m, fs⟩ (fun u =>
      u.pc = here + 90 ∧ Keeps u.regs r ∧ u.regs 1 = readLE m btcdAMD64WriterAssertBase 8 ∧
      u.regs 2 = readLE m (readLE m btcdAMD64WriterAssertBase 8) 8 ∧
      u.regs 3 = ((readLE m (btcdAMD64HashITabBase + 16) 4).truncate 32).zeroExtend 64 ∧
      u.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, addZero]
  exact ⟨cell, mask, hash, by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl⟩

/-- The state after the lookup. A hit is after the load of the table, and a
miss is at the call of the runtime. -/
def Looked (p : Permissions) (H : GoHeap) (r : Nat → Word) (m : Memory) (u : State) : Prop :=
  Keeps u.regs r ∧ u.mem = m ∧
    ((u.pc = here + 147 ∧ writerAssert.Table p H m (u.regs 0)) ∨
      (u.pc = here + 117 ∧ u.regs 7 = 0 ∧ u.regs 8 = btcdAMD64ShaDigestPointerTypeBase))

/-- One probe reads one entry of the cache. -/
private theorem probeOne (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size)
    (read : UserSpan p.readable (GoAssert.slot (r 1) (r 2) (r 3)) 8) :
    CheckedArrives p ⟨here + 90, r, f, m, fs⟩ (fun u =>
      Keeps u.regs r ∧ u.mem = m ∧ u.regs 1 = r 1 ∧ u.regs 2 = r 2 ∧ u.regs 6 = r 3 ∧
      u.regs 3 = (r 3 &&& r 2) <<< 4 ∧ u.regs 8 = btcdAMD64ShaDigestPointerTypeBase ∧
      u.regs 7 = readLE m (GoAssert.slot (r 1) (r 2) (r 3)) 8 ∧
      ((u.pc = here + 142 ∧ u.regs 7 = btcdAMD64ShaDigestPointerTypeBase) ∨
        (u.pc = here + 117 ∧ u.regs 7 ≠ btcdAMD64ShaDigestPointerTypeBase))) := by
  have place : GoAssert.slot (r 1) (r 2) (r 3) = (r 3 &&& r 2) <<< 4 + (8 + r 1) :=
    BitVec.add_assoc _ _ _
  rw [place] at read ⊢
  x86_block mapped
  simp only [zeroAdd, BitVec.add_comm (r 1) 8]
  refine ⟨read, ?_⟩
  by_cases hit : readLE m ((r 3 &&& r 2) <<< 4 + (8 + r 1)) 8 = btcdAMD64ShaDigestPointerTypeBase
  · rw [ite_eq_left (beq_iff_eq.mpr (hit.trans (by decide)))]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
      (by decide : here + (90 + (3 + (3 + (4 + (5 + (7 + 3257776)))))) = _), rfl, .inl ⟨rfl, hit⟩⟩
  rw [ite_eq_right fun same => hit ((beq_iff_eq.mp same).trans (by decide))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    (by decide : here + (90 + (3 + (3 + (4 + (5 + (7 + 3257776)))))) = _), rfl, .inr ⟨rfl, hit⟩⟩

/-- A miss at an entry in use moves to the next entry. -/
private theorem nextEntry (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size) (used : r 7 ≠ 0) :
    CheckedArrives p ⟨here + 117, r, f, m, fs⟩ (fun u =>
      u.pc = here + 90 ∧ Keeps u.regs r ∧ u.regs 1 = r 1 ∧ u.regs 2 = r 2 ∧
        u.regs 3 = r 6 + 1 ∧ u.mem = m) := by
  x86_block mapped
  rw [ite_eq_left (by simpa using used)]
  x86_block mapped 90
  exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- A hit loads the method table from the entry. -/
private theorem loadTable (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size)
    (read : UserSpan p.readable (r 3 + (r 1 + 16)) 8) :
    CheckedArrives p ⟨here + 142, r, f, m, fs⟩ (fun u =>
      u.pc = here + 147 ∧ Keeps u.regs r ∧ u.regs 0 = readLE m (r 3 + (r 1 + 16)) 8 ∧
        u.mem = m) := by
  x86_block mapped 147
  simp only [zeroAdd]
  exact ⟨read, by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The loop over the entries ends for every valid cache. -/
theorem probe (mapped : Mapped here btcdAMD64DoubleHashRaw m) (user : Canonical p)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size) :
    ∀ (n : Nat) (r : Nat → Word) (f : Flags) (fs : Word),
    writerAssert.Probe p H m (r 1) (r 2) n (r 3) →
      CheckedArrives p ⟨here + 90, r, f, m, fs⟩ (Looked p H r m) := by
  intro n
  induction n with
  | zero =>
    intro r f fs ⟨entry, last⟩
    obtain ⟨here', ⟨pc, q, f', h, fs'⟩, path, keep, mem, r1, -, -, r3, r8, key, route⟩ :=
      probeOne (f := f) (fs := fs) mapped ex
        (by simpa using user.read (entry.2.1.field 0 8 (by decide)))
    obtain rfl : h = m := mem
    rcases route with ⟨at_, hit⟩ | ⟨at_, miss⟩
    · obtain rfl : pc = _ := at_
      rcases last with empty | ⟨-, table⟩
      · rw [key, empty] at hit
        exact absurd hit (by decide)
      have place : q 3 + (q 1 + 16) = GoAssert.slot (r 1) (r 2) (r 3) + 8 := by
        change q 3 = _ at r3
        change q 1 = _ at r1
        rw [r3, r1, GoAssert.slot]
        generalize (r 3 &&& r 2) <<< 4 = x
        generalize r 1 = y
        bv_decide
      obtain ⟨-, u, rest, upc, keep', u0, um⟩ := loadTable (r := q) (f := f') (fs := fs') mapped ex
        (by rw [place]; exact user.read (entry.2.1.field 8 8 (by decide)))
      refine ⟨here', u, path.trans rest, keep.trans keep', um, .inl ⟨upc, ?_⟩⟩
      rw [u0, place]
      exact table
    rcases last with empty | ⟨hit, -⟩
    · exact ⟨here', _, path, keep, rfl, .inr ⟨at_, key.trans empty, r8⟩⟩
    exact absurd (key.trans hit) miss
  | succ n ih =>
    intro r f fs ⟨entry, used, other, rest⟩
    obtain ⟨here', ⟨pc, q, f', h, fs'⟩, path, keep, mem, r1, r2, r6, -, -, key, route⟩ :=
      probeOne (f := f) (fs := fs) mapped ex
        (by simpa using user.read (entry.2.1.field 0 8 (by decide)))
    obtain rfl : h = m := mem
    rcases route with ⟨-, hit⟩ | ⟨at_, -⟩
    · exact absurd (key.symm.trans hit) other
    obtain rfl : pc = _ := at_
    obtain ⟨-, ⟨pc, w, f2, h, fs2⟩, more, at_, keep', w1, w2, w3, mem⟩ :=
      nextEntry (r := q) (f := f') (fs := fs') mapped ex (by
        change q 7 = _ at key
        rwa [key])
    obtain rfl : h = _ := mem
    obtain rfl : pc = _ := at_
    obtain ⟨-, u, last, keep2, mem, route⟩ := ih w f2 fs2 (by
      change w 1 = _ at w1
      change w 2 = _ at w2
      change w 3 = _ at w3
      change q 1 = _ at r1
      change q 2 = _ at r2
      change q 6 = _ at r6
      rwa [w1, w2, w3, r1, r2, r6])
    exact ⟨here', u, (path.trans more).trans last, (keep.trans keep').trans keep2, mem, route⟩

/-- After the runtime call the driver joins the path of a hit. -/
theorem skipHit (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size) :
    CheckedArrives p ⟨here + 140, r, f, m, fs⟩ (fun u =>
      u.pc = here + 147 ∧ Keeps u.regs r ∧ u.regs 0 = r 0 ∧ u.mem = m) := by
  x86_block mapped 147
  exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The driver calls the code of the closure with the table and the digest. -/
theorem callClosure (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size) (stack : r 4 = sp)
    (arg : UserSpan p.readable (sp + 144) 8) (obj : UserSpan p.readable (sp + 88) 8)
    (read : UserSpan p.readable closure 8) (write : UserSpan p.writable (sp - 8) 8)
    (saved : readLE m (sp + 144) 8 = closure) (entry : readLE m closure 8 = code)
    (canonical : code.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 147, r, f, m, fs⟩ (fun u =>
      u.pc = code ∧ u.regs 4 = sp - 8 ∧ u.regs 14 = r 14 ∧ u.regs 46 = r 46 ∧
      u.regs 47 = r 47 ∧ u.regs 2 = closure ∧ u.regs 0 = r 0 ∧
      u.regs 3 = readLE m (sp + 88) 8 ∧ u.mem = storeLE 8 m (sp - 8) (here + 165)) := by
  x86_block mapped
  simp only [zeroAdd, addZero, stack, saved, entry]
  exact ⟨arg, read, obj, write, canonical, _, .refl, by repeat' constructor⟩

/-- The driver restores the frame pointer, frees the frame and returns. -/
theorem leave (mapped : Mapped here btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable here btcdAMD64DoubleHashRaw.size) (stack : r 4 = sp)
    (base : UserSpan p.readable (sp + 96) 8) (ret : UserSpan p.readable (sp + 104) 8)
    (saved : readLE m (sp + 104) 8 = t) (canonical : t.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 236, r, f, m, fs⟩ (fun u =>
      u.pc = t ∧ u.regs 4 = sp + 112 ∧ u.regs 5 = readLE m (sp + 96) 8 ∧ u.regs 14 = r 14 ∧
      u.regs 46 = r 46 ∧ u.regs 47 = r 47 ∧ u.mem = m) := by
  x86_block mapped
  simp only [stack]
  exact ⟨base, ret, by erw [saved]; exact canonical, saved, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.HashDriver
