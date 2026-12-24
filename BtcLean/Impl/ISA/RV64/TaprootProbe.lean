import BtcLean.Impl.ISA.RV64.TaprootDigest

/-!
  # The writer table for the nested digest of the BIP341 signature hash on RV64

  For SINGLE the function turns its second digest into an io.Writer. It looks
  for the method table in the cache of the assertion, as DoubleHashRaw does.

  Checked claims:
  * The lookup ends at the hit or at the runtime call for every valid cache.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {m : Memory} {r : Nat → Word}

/-- The state after the lookup in the routine. A hit is at the load of the table, and a miss
is at the call of the runtime. -/
def Looked (p : Permissions) (H : GoHeap) (r : Nat → Word) (m : Memory) (u : State) : Prop :=
  u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧ u.regs 14 = r 14 ∧ u.mem = m ∧
    ((u.pc = here + 1446 ∧ writerAssert.Table p H m (u.regs 10)) ∨
      (u.pc = here + 1426 ∧ u.regs 9 = 0 ∧ u.regs 10 = r 10 ∧
        u.regs 11 = btcdRV64ShaDigestPointerTypeBase))

/-- One probe reads one entry of the cache. -/
private theorem probeOne (mapped : Mapped here btcdRV64TaprootSignatureHash m)
    (ex : TextAccess p here btcdRV64TaprootSignatureHash.size)
    (entry : GoAssert.Kept p H (GoAssert.slot (r 5) (r 7) (r 6)) 16) :
    CheckedArrives p ⟨here + 1402, r, m⟩ (fun u =>
      u.regs 2 = r 2 ∧ u.regs 27 = r 27 ∧ u.regs 14 = r 14 ∧ u.mem = m ∧ u.regs 10 = r 10 ∧
      u.regs 8 = GoAssert.slot (r 5) (r 7) (r 6) ∧
      u.regs 11 = btcdRV64ShaDigestPointerTypeBase ∧ u.regs 5 = r 5 ∧ u.regs 7 = r 7 ∧
      u.regs 9 = readLE m (GoAssert.slot (r 5) (r 7) (r 6)) 8 ∧
      ((u.pc = here + 1444 ∧ u.regs 9 = btcdRV64ShaDigestPointerTypeBase) ∨
        (u.pc = here + 1426 ∧ u.regs 9 ≠ btcdRV64ShaDigestPointerTypeBase ∧
          u.regs 6 = r 6))) := by
  have read : DataAccess p.readable (GoAssert.slot (r 5) (r 7) (r 6)) 8 :=
    ⟨entry.1, by simpa using entry.2.1.field 0 8 (by decide)⟩
  have place : GoAssert.slot (r 5) (r 7) (r 6) = (r 6 &&& r 7) <<< 4 + (8 + r 5) :=
    BitVec.add_assoc _ _ _
  rw [place] at read ⊢
  rv_block mapped 1402 1426 1444
  refine ⟨read, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, (by decide : here +
    (1402 + (4 + (2 + (2 + (2 + (2 + (2560000 + -606))))))) = _), rfl, rfl, rfl, ?_⟩
  by_cases hit : readLE m ((r 6 &&& r 7) <<< 4 + (8 + r 5)) 8 = btcdRV64ShaDigestPointerTypeBase
  · refine .inl ⟨(ite_eq_left (beq_iff_eq.mpr ?_)).trans (by decide), hit⟩
    exact Eq.trans (by decide) hit.symm
  refine .inr ⟨(ite_eq_right fun same => hit ?_).trans (by decide), hit, rfl⟩
  exact (beq_iff_eq.mp same).symm.trans (by decide)

/-- A miss at an entry in use moves to the next entry. -/
private theorem nextEntry (mapped : Mapped here btcdRV64TaprootSignatureHash m)
    (ex : TextAccess p here btcdRV64TaprootSignatureHash.size) (used : r 9 ≠ 0) :
    CheckedArrives p ⟨here + 1426, r, m⟩ (fun u =>
      u.pc = here + 1402 ∧ u.regs = Btcd.RiscV.put r 6 (r 6 + 1) ∧ u.mem = m) := by
  rv_block mapped 1402
  exact ⟨_, .refl, (ite_eq_left (bne_iff_ne.mpr used)).trans (by decide), rfl, rfl⟩

/-- A hit loads the method table from the entry. -/
private theorem loadTable (mapped : Mapped here btcdRV64TaprootSignatureHash m)
    (ex : TextAccess p here btcdRV64TaprootSignatureHash.size)
    (read : DataAccess p.readable (r 8 + 8) 8) :
    CheckedArrives p ⟨here + 1444, r, m⟩ (fun u =>
      u.pc = here + 1446 ∧ u.regs = Btcd.RiscV.put r 10 (readLE m (r 8 + 8) 8) ∧
        u.mem = m) := by
  rv_block mapped 1446
  exact ⟨read, _, .refl, rfl, rfl, rfl⟩

/-- The loop over the entries ends for every valid cache. -/
theorem probe (mapped : Mapped here btcdRV64TaprootSignatureHash m)
    (ex : TextAccess p here btcdRV64TaprootSignatureHash.size) :
    ∀ (n : Nat) (r : Nat → Word), writerAssert.Probe p H m (r 5) (r 7) n (r 6) →
      CheckedArrives p ⟨here + 1402, r, m⟩ (Looked p H r m) := by
  intro n
  induction n with
  | zero =>
    intro r ⟨entry, last⟩
    obtain ⟨⟨pc, q, h⟩, path, sp, g, x, mem, a0, at_, a1, -, -, key, route⟩ :=
      probeOne mapped ex entry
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
      refine ⟨u, path.trans rest, by rw [ur]; exact sp, by rw [ur]; exact g, by rw [ur]; exact x,
        um, .inl ⟨upc, ?_⟩⟩
      change q 8 = _ at at_
      rw [ur, at_]
      exact table
    rcases last with empty | ⟨hit, -⟩
    · exact ⟨_, path, sp, g, x, rfl, .inr ⟨here, key.trans empty, a0, a1⟩⟩
    exact absurd (key.trans hit) miss
  | succ n ih =>
    intro r ⟨entry, used, other, rest⟩
    obtain ⟨⟨pc, q, h⟩, path, sp, g, x, mem, a0, -, -, b, k, key, route⟩ := probeOne mapped ex entry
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
    have goal := ih (Btcd.RiscV.put q 6 (q 6 + 1)) (by
      change writerAssert.Probe p H _ (q 5) (q 7) n (q 6 + 1)
      change q 6 = _ at step
      change q 5 = _ at b
      change q 7 = _ at k
      rwa [step, b, k])
    obtain ⟨u, last, sp', g', x', mem, route⟩ := goal
    refine ⟨u, (path.trans more).trans last, sp'.trans sp, g'.trans g, x'.trans x, mem, ?_⟩
    exact route.imp id fun h => ⟨h.1, h.2.1, h.2.2.1.trans a0, h.2.2.2⟩

end BtcLean.Impl.ISA.RV64.Taproot
