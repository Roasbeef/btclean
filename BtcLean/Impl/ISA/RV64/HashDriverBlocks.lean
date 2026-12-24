import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # The blocks of DoubleHashRaw that depend on its caller

  DoubleHashRaw looks up the writer table of its digest in the runtime's
  assertion cache, calls the closure it was given and returns to its caller.
  These blocks hold for every valid cache, every closure and every return link.

  Checked claims:
  * The lookup ends at the hit or at the runtime call for every valid cache.
  * The call passes the table and the digest to the code of the closure.
-/

namespace BtcLean.Impl.ISA.RV64.HashDriver

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {m : Memory} {r : Nat → Word} {b k f closure t : Word}
  {n : Nat} {s : State}

/-- The driver loads the type hash and the mask of the cache. -/
theorem loadMask (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (hash : DataAccess p.readable (btcdRV64HashITabBase + 16) 4)
    (mask : DataAccess p.readable (r 5) 8) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 112, r, m⟩ (fun u =>
      u.pc = btcdRV64DoubleHashRawBase + 124 ∧ u.regs 6 = readLE m (btcdRV64HashITabBase + 16) 4 ∧
      u.regs 7 = readLE m (r 5) 8 ∧ u.regs 5 = r 5 ∧ u.regs 10 = r 10 ∧
      u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧ u.mem = m) := by
  rv_block mapped 124
  exact ⟨hash, mask, _, .refl, by repeat' constructor⟩

/-- The state after the lookup. A hit is at the load of the table, and a miss
is at the call of the runtime. -/
def Looked (p : Permissions) (H : GoHeap) (r : Nat → Word) (m : Memory) (u : State) : Prop :=
  u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧ u.mem = m ∧
    ((u.pc = btcdRV64DoubleHashRawBase + 164 ∧ writerAssert.Table p H m (u.regs 10)) ∨
      (u.pc = btcdRV64DoubleHashRawBase + 148 ∧ u.regs 9 = 0 ∧ u.regs 10 = r 10 ∧
        u.regs 11 = btcdRV64ShaDigestPointerTypeBase))

/-- One probe reads one entry of the cache. -/
private theorem probeOne (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (entry : GoAssert.Kept p H (GoAssert.slot (r 5) (r 7) (r 6)) 16) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 124, r, m⟩ (fun u =>
      u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧ u.mem = m ∧ u.regs 10 = r 10 ∧
      u.regs 8 = GoAssert.slot (r 5) (r 7) (r 6) ∧
      u.regs 11 = btcdRV64ShaDigestPointerTypeBase ∧ u.regs 5 = r 5 ∧ u.regs 7 = r 7 ∧
      u.regs 9 = readLE m (GoAssert.slot (r 5) (r 7) (r 6)) 8 ∧
      ((u.pc = btcdRV64DoubleHashRawBase + 162 ∧ u.regs 9 = btcdRV64ShaDigestPointerTypeBase) ∨
        (u.pc = btcdRV64DoubleHashRawBase + 148 ∧ u.regs 9 ≠ btcdRV64ShaDigestPointerTypeBase ∧
          u.regs 6 = r 6))) := by
  have read : DataAccess p.readable (GoAssert.slot (r 5) (r 7) (r 6)) 8 :=
    ⟨entry.1, by simpa using entry.2.1.field 0 8 (by decide)⟩
  have place : GoAssert.slot (r 5) (r 7) (r 6) = (r 6 &&& r 7) <<< 4 + (8 + r 5) :=
    BitVec.add_assoc _ _ _
  rw [place] at read ⊢
  rv_block mapped 124 148 162
  refine ⟨read, _, .refl, rfl, rfl, rfl, rfl, rfl, (by decide : btcdRV64DoubleHashRawBase +
    (124 + (4 + (2 + (2 + (2 + (2 + (2801664 + -1848))))))) = _), rfl, rfl, rfl, ?_⟩
  by_cases hit : readLE m ((r 6 &&& r 7) <<< 4 + (8 + r 5)) 8 = btcdRV64ShaDigestPointerTypeBase
  · refine .inl ⟨(ite_eq_left (beq_iff_eq.mpr ?_)).trans (by decide), hit⟩
    exact Eq.trans (by decide) hit.symm
  refine .inr ⟨(ite_eq_right fun same => hit ?_).trans (by decide), hit, rfl⟩
  exact (beq_iff_eq.mp same).symm.trans (by decide)

/-- A miss at an entry in use moves to the next entry. -/
private theorem nextEntry (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) (used : r 9 ≠ 0) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 148, r, m⟩ (fun u =>
      u.pc = btcdRV64DoubleHashRawBase + 124 ∧ u.regs = put r 6 (r 6 + 1) ∧ u.mem = m) := by
  rv_block mapped 124
  exact ⟨_, .refl, (ite_eq_left (bne_iff_ne.mpr used)).trans (by decide), rfl, rfl⟩

/-- A hit loads the method table from the entry. -/
private theorem loadTable (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (read : DataAccess p.readable (r 8 + 8) 8) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 162, r, m⟩ (fun u =>
      u.pc = btcdRV64DoubleHashRawBase + 164 ∧ u.regs = put r 10 (readLE m (r 8 + 8) 8) ∧
        u.mem = m) := by
  rv_block mapped 164
  exact ⟨read, _, .refl, rfl, rfl, rfl⟩

/-- The loop over the entries ends for every valid cache. -/
theorem probe (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) :
    ∀ (n : Nat) (r : Nat → Word), writerAssert.Probe p H m (r 5) (r 7) n (r 6) →
      CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 124, r, m⟩ (Looked p H r m) := by
  intro n
  induction n with
  | zero =>
    intro r ⟨entry, last⟩
    obtain ⟨⟨pc, q, h⟩, path, sp, g, mem, a0, at_, a1, -, -, key, route⟩ := probeOne mapped ex entry
    obtain rfl : h = m := mem
    rcases route with ⟨here, hit⟩ | ⟨here, miss, -⟩
    · obtain rfl : pc = _ := here
      rcases last with empty | ⟨-, table⟩
      · rw [key, empty] at hit
        exact absurd hit (by decide)
      obtain ⟨u, rest, upc, ur, um⟩ := loadTable (r := q) mapped ex (by
        change q 8 = _ at at_
        rw [at_]
        have base := entry.1
        refine ⟨?_, entry.2.1.field 8 8 (by decide)⟩
        rw [BitVec.toNat_add]
        change (_ + 8) % _ % 8 = 0
        omega)
      refine ⟨u, path.trans rest, by rw [ur]; exact sp, by rw [ur]; exact g, um,
        .inl ⟨upc, ?_⟩⟩
      change q 8 = _ at at_
      rw [ur, at_]
      exact table
    rcases last with empty | ⟨hit, -⟩
    · exact ⟨_, path, sp, g, rfl, .inr ⟨here, key.trans empty, a0, a1⟩⟩
    exact absurd (key.trans hit) miss
  | succ n ih =>
    intro r ⟨entry, used, other, rest⟩
    obtain ⟨⟨pc, q, h⟩, path, sp, g, mem, a0, -, -, b, k, key, route⟩ := probeOne mapped ex entry
    obtain rfl : h = m := mem
    rcases route with ⟨-, hit⟩ | ⟨here, -, step⟩
    · exact absurd (key.symm.trans hit) other
    obtain rfl : pc = _ := here
    obtain ⟨⟨pc, w, h⟩, more, here, wr, mem⟩ := nextEntry (r := q) mapped ex (by
      change q 9 = _ at key
      rwa [key])
    obtain rfl : h = _ := mem
    obtain rfl : pc = _ := here
    obtain rfl : w = _ := wr
    have goal := ih (put q 6 (q 6 + 1)) (by
      change writerAssert.Probe p H _ (q 5) (q 7) n (q 6 + 1)
      change q 6 = _ at step
      change q 5 = _ at b
      change q 7 = _ at k
      rwa [step, b, k])
    obtain ⟨u, last, sp', g', mem, route⟩ := goal
    refine ⟨u, (path.trans more).trans last, sp'.trans sp, g'.trans g, mem, ?_⟩
    exact route.imp id fun h => ⟨h.1, h.2.1, h.2.2.1.trans a0, h.2.2.2⟩

/-- After the runtime call the driver joins the path of a hit. -/
theorem skipHit (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 158, r, m⟩ (fun u =>
      u.pc = btcdRV64DoubleHashRawBase + 164 ∧ u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧
      u.regs 10 = r 10 ∧ u.mem = m) := by
  rv_block mapped 164
  exact ⟨_, .refl, (by decide : btcdRV64DoubleHashRawBase + (158 + 6) = _), rfl, rfl, rfl, rfl⟩

/-- The driver calls the code of the closure with the table and the digest. -/
theorem callClosure (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (arg : DataAccess p.readable (r 2 + 144) 8) (obj : DataAccess p.readable (r 2 + 96) 8)
    (read : DataAccess p.readable closure 8) (saved : readLE m (r 2 + 144) 8 = closure)
    (code : readLE m closure 8 = f) (even : f &&& ~~~1 = f) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 164, r, m⟩ (fun u =>
      u.pc = f ∧ u.regs 1 = btcdRV64DoubleHashRawBase + 176 ∧ u.regs 26 = closure ∧
      u.regs 10 = r 10 ∧ u.regs 11 = readLE m (r 2 + 96) 8 ∧ u.regs 2 = r 2 ∧
      u.regs 27 = r 27 ∧ u.mem = m) := by
  rv_block mapped
  rw [saved]
  refine ⟨arg, read, obj, _, .refl, ?_, (by decide : btcdRV64DoubleHashRawBase +
    (164 + (2 + (4 + (2 + 4)))) = _), rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact (congrArg (· &&& ~~~1) code).trans even

/-- The driver restores its link, frees the frame and returns. -/
theorem leave (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (read : DataAccess p.readable (r 2) 8) (saved : readLE m (r 2) 8 = t)
    (even : t &&& ~~~1 = t) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 356, r, m⟩ (fun u =>
      u.pc = t ∧ u.regs 2 = r 2 + 104 ∧ u.regs 27 = r 27 ∧ u.mem = m) := by
  rv_block mapped
  rw [saved]
  exact ⟨read, even, trivial⟩

end BtcLean.Impl.ISA.RV64.HashDriver
