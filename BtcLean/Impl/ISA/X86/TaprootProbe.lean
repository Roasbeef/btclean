import BtcLean.Impl.ISA.X86.TaprootDigest

/-!
  # The writer table for the nested digest of the BIP341 signature hash on x86-64

  For SINGLE the function turns its second digest into an io.Writer. It looks
  for the method table in the cache of the assertion, as DoubleHashRaw does.

  Checked claims:
  * The lookup ends at the hit or at the runtime call for every valid cache.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The state after the lookup in the function. A hit is after the load of the
table, and a miss is before the call of the runtime. The record of the output
stays in its register. -/
def Looked (p : Permissions) (H : GoHeap) (r : Nat → Word) (m : Memory) (u : State) : Prop :=
  Keeps u.regs r ∧ u.regs 6 = r 6 ∧ u.mem = m ∧
    ((u.pc = here + 2008 ∧ writerAssert.Table p H m (u.regs 0)) ∨
      (u.pc = here + 1979 ∧ u.regs 3 = btcdAMD64ShaDigestPointerTypeBase))

/-- One probe reads one entry of the cache. -/
private theorem probeOne (mapped : Mapped here btcdAMD64TaprootSignatureHash m)
    (ex : UserSpan p.executable here btcdAMD64TaprootSignatureHash.size)
    (read : UserSpan p.readable (GoAssert.slot (r 2) (r 8) (r 9)) 8) :
    CheckedArrives p ⟨here + 1943, r, f, m, fs⟩ (fun u =>
      Keeps u.regs r ∧ u.regs 6 = r 6 ∧ u.mem = m ∧ u.regs 2 = r 2 ∧ u.regs 8 = r 8 ∧
      u.regs 10 = r 9 ∧ u.regs 9 = (r 9 &&& r 8) <<< 4 ∧
      u.regs 3 = btcdAMD64ShaDigestPointerTypeBase ∧
      u.regs 11 = readLE m (GoAssert.slot (r 2) (r 8) (r 9)) 8 ∧
      ((u.pc = here + 2003 ∧ u.regs 11 = btcdAMD64ShaDigestPointerTypeBase) ∨
        (u.pc = here + 1970 ∧ u.regs 11 ≠ btcdAMD64ShaDigestPointerTypeBase))) := by
  have place : GoAssert.slot (r 2) (r 8) (r 9) = (r 9 &&& r 8) <<< 4 + (8 + r 2) :=
    BitVec.add_assoc _ _ _
  rw [place] at read ⊢
  x86_block mapped
  simp only [zeroAdd, BitVec.add_comm (r 2) 8]
  refine ⟨read, ?_⟩
  by_cases hit : readLE m ((r 9 &&& r 8) <<< 4 + (8 + r 2)) 8 = btcdAMD64ShaDigestPointerTypeBase
  · rw [ite_eq_left (beq_iff_eq.mpr (hit.trans (by decide)))]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
      by change here + _ = _; decide, rfl, .inl ⟨rfl, hit⟩⟩
  rw [ite_eq_right fun same => hit ((beq_iff_eq.mp same).trans (by decide))]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    by change here + _ = _; decide, rfl, .inr ⟨rfl, hit⟩⟩

/-- A miss at an entry in use moves to the next entry. -/
private theorem nextEntry (mapped : Mapped here btcdAMD64TaprootSignatureHash m)
    (ex : UserSpan p.executable here btcdAMD64TaprootSignatureHash.size) (used : r 11 ≠ 0) :
    CheckedArrives p ⟨here + 1970, r, f, m, fs⟩ (fun u =>
      u.pc = here + 1943 ∧ Keeps u.regs r ∧ u.regs 6 = r 6 ∧ u.regs 2 = r 2 ∧ u.regs 8 = r 8 ∧
        u.regs 9 = r 10 + 1 ∧ u.mem = m) := by
  x86_block mapped 1943
  rw [ite_eq_left (by simpa using used)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, zeroAdd _, rfl⟩

/-- A miss at a free entry ends the loop. -/
private theorem lastEntry (mapped : Mapped here btcdAMD64TaprootSignatureHash m)
    (ex : UserSpan p.executable here btcdAMD64TaprootSignatureHash.size) (free : r 11 = 0) :
    CheckedArrives p ⟨here + 1970, r, f, m, fs⟩ (fun u =>
      u.pc = here + 1979 ∧ Keeps u.regs r ∧ u.regs 6 = r 6 ∧ u.regs 3 = r 3 ∧ u.mem = m) := by
  x86_block mapped 1943
  rw [ite_eq_right (by simp [free])]
  exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- A hit loads the method table from the entry. -/
private theorem loadTable (mapped : Mapped here btcdAMD64TaprootSignatureHash m)
    (ex : UserSpan p.executable here btcdAMD64TaprootSignatureHash.size)
    (read : UserSpan p.readable (r 9 + (r 2 + 16)) 8) :
    CheckedArrives p ⟨here + 2003, r, f, m, fs⟩ (fun u =>
      u.pc = here + 2008 ∧ Keeps u.regs r ∧ u.regs 6 = r 6 ∧
        u.regs 0 = readLE m (r 9 + (r 2 + 16)) 8 ∧ u.mem = m) := by
  x86_block mapped 2008
  simp only [zeroAdd]
  exact ⟨read, by dsimp only; decide, _, .refl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The loop over the entries ends for every valid cache. -/
theorem probe (mapped : Mapped here btcdAMD64TaprootSignatureHash m) (user : Canonical p)
    (ex : UserSpan p.executable here btcdAMD64TaprootSignatureHash.size) :
    ∀ (n : Nat) (r : Nat → Word) (f : Flags) (fs : Word),
    writerAssert.Probe p H m (r 2) (r 8) n (r 9) →
      CheckedArrives p ⟨here + 1943, r, f, m, fs⟩ (Looked p H r m) := by
  intro n
  induction n with
  | zero =>
    intro r f fs ⟨entry, last⟩
    obtain ⟨here', ⟨pc, q, f', h, fs'⟩, path, keep, same, mem, r2, -, -, r9, r3, key, route⟩ :=
      probeOne (f := f) (fs := fs) mapped ex
        (by simpa using user.read (entry.2.1.field 0 8 (by decide)))
    obtain rfl : h = m := mem
    rcases route with ⟨at_, hit⟩ | ⟨at_, miss⟩
    · obtain rfl : pc = _ := at_
      rcases last with empty | ⟨-, table⟩
      · rw [key, empty] at hit
        exact absurd hit (by decide)
      have place : q 9 + (q 2 + 16) = GoAssert.slot (r 2) (r 8) (r 9) + 8 := by
        change q 9 = _ at r9
        change q 2 = _ at r2
        rw [r9, r2, GoAssert.slot]
        generalize (r 9 &&& r 8) <<< 4 = x
        generalize r 2 = y
        bv_decide
      obtain ⟨-, u, rest, upc, keep', same', u0, um⟩ :=
        loadTable (r := q) (f := f') (fs := fs') mapped ex
          (by rw [place]; exact user.read (entry.2.1.field 8 8 (by decide)))
      refine ⟨here', u, path.trans rest, keep.trans keep', same'.trans same, um,
        .inl ⟨upc, ?_⟩⟩
      rw [u0, place]
      exact table
    rcases last with empty | ⟨hit, -⟩
    · obtain rfl : pc = _ := at_
      obtain ⟨-, u, rest, upc, keep', same', u3, um⟩ :=
        lastEntry (r := q) (f := f') (fs := fs') mapped ex (key.trans empty)
      exact ⟨here', u, path.trans rest, keep.trans keep', same'.trans same, um,
        .inr ⟨upc, u3.trans r3⟩⟩
    exact absurd (key.trans hit) miss
  | succ n ih =>
    intro r f fs ⟨entry, used, other, rest⟩
    obtain ⟨here', ⟨pc, q, f', h, fs'⟩, path, keep, same, mem, r2, r8, r10, -, -, key, route⟩ :=
      probeOne (f := f) (fs := fs) mapped ex
        (by simpa using user.read (entry.2.1.field 0 8 (by decide)))
    obtain rfl : h = m := mem
    rcases route with ⟨-, hit⟩ | ⟨at_, -⟩
    · exact absurd (key.symm.trans hit) other
    obtain rfl : pc = _ := at_
    obtain ⟨-, ⟨pc, w, f2, h, fs2⟩, more, at_, keep', same', w2, w8, w9, mem⟩ :=
      nextEntry (r := q) (f := f') (fs := fs') mapped ex (by
        change q 11 = _ at key
        rwa [key])
    obtain rfl : h = _ := mem
    obtain rfl : pc = _ := at_
    obtain ⟨-, u, last, keep2, same2, mem, route⟩ := ih w f2 fs2 (by
      change w 2 = _ at w2
      change w 8 = _ at w8
      change w 9 = _ at w9
      change q 2 = _ at r2
      change q 8 = _ at r8
      change q 10 = _ at r10
      rwa [w2, w8, w9, r2, r8, r10])
    exact ⟨here', u, (path.trans more).trans last, (keep.trans keep').trans keep2,
      same2.trans (same'.trans same), mem, route⟩

end BtcLean.Impl.ISA.X86.Taproot
