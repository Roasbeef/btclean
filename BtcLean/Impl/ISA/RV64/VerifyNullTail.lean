import BtcLean.Impl.ISA.RV64.VerifyStackFinish

/-!
  # A trailing empty vector in the Core stack destructor

  A failed comparison leaves an empty result above allocated items.
  The empty slot extends the cursor range without adding a delete.

  Checked claims:
  * The final null header remains readable through earlier releases.
  * A cursor before the empty slot is strictly before the stack end.
  * The last empty slot advances without a delete request.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

/-- The last vector is a readable null slot protected through
the earlier deletes. Its end address fits in a machine word. -/
structure NullTail (p : Permissions) (keep : Word → Prop) (m : Memory) (last : Word) : Prop where
  /-- Loading the vector's first pointer is safe. -/
  access : DataAccess p.readable last 8
  /-- The runtime must preserve the loaded word. -/
  held : Span keep last 8
  /-- The last vector has no allocation. -/
  empty : readLE m last 8 = 0
  /-- The cursor can advance past this slot without wrapping. -/
  fits : last.toNat + 24 < 2 ^ 64

variable {keep : Word → Prop} {last : Word} {m heap : Memory}

/-- A delete preserving the headers also preserves the null slot. -/
theorem NullTail.after (h : NullTail p keep m last) (same : Tokenizer.Keeps keep m heap) :
    NullTail p keep heap last :=
  ⟨h.access, h.held, (same.read h.held).trans h.empty, h.fits⟩

/-- A pending prefix cannot start at the end of the following
null header, even when it contains no allocated items. -/
theorem Pending.beforeNull (h : Pending p keep m slot rest)
    (tail : NullTail p keep m (stackEnd slot rest)) :
    slot ≠ stackEnd slot rest + 24 := by
  have lower : (stackEnd slot rest).toNat = slot.toNat + 24 * rest.length := by
    have bound := h.fits
    rw [stackEnd, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 24 * rest.length < 2 ^ 64 by omega), Nat.mod_eq_of_lt bound]
  intro eq
  have upper := tail.fits
  have same := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt upper] at same
  omega

/-- Once the last payload has been deleted the next iteration
loads a null pointer and skips straight to the cursor increment. -/
theorem NullTail.skip (h : NullTail p keep s.mem (slot + 24))
    (env : Cleanup p live base sp guard canary r s.mem)
    (pc : s.pc = base + 448) (leave : Leaving r sp guard verdict s.regs)
    (cur : s.regs 8 = slot) (stop : s.regs 9 = slot + 24 + 24) :
    CheckedArrives p s (fun t =>
      t.pc = base + 448 ∧ t.mem = s.mem ∧ Leaving r sp guard verdict t.regs ∧
      t.regs 8 = slot + 24 ∧ t.regs 9 = slot + 24 + 24) := by
  obtain ⟨loc, rs, mem⟩ := s
  dsimp only at pc leave cur stop h env
  subst loc
  have more : slot + 24 ≠ slot + 24 + 24 := by
    have limit := h.fits
    intro eq
    have same := congrArg BitVec.toNat eq
    conv_rhs at same => rw [BitVec.toNat_add, show (24 : Word).toNat = 24 from rfl,
      Nat.mod_eq_of_lt limit]
    omega
  obtain ⟨t, path, target, same, held, start, endAt, _⟩ :=
    destroyNext env.code.1 leave cur stop more h.access h.empty env.code.2.1
  rw [ite_eq_left rfl] at target
  exact ⟨t, path, target, same, held, start, endAt⟩

end BtcLean.Impl.ISA.RV64.Verify
