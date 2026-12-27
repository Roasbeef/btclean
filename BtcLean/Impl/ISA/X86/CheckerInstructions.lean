import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # The x86-64 checker key copy and cache argument

  The checker copies whole words before the final key byte, retests
  the tag and pushes the cache pointer for SignatureHash. A disjoint
  forward copy reads the initial source bytes in their original order.

  Checked claims:
  * The linked shift, word copy, stack push and tag comparison decode.
  * The shift uses ECX. The copy checks both spans and consumes RCX.
  * The copy preserves surrounding bytes. Reverse, overlapping or
    wrapping copies have no successor in this model.
  * The push reads the checker slot before writing below RSP.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The four checker instructions decode at their linked offsets with
the measured lengths, registers and displacements. -/
theorem checkerInstructions_decode :
    decodeAt coreAMD64CheckECDSASignature 130 = some (.shrEcx3, 3) ∧
    decodeAt coreAMD64CheckECDSASignature 139 = some (.repMovsq, 3) ∧
    decodeAt coreAMD64CheckECDSASignature 356 = some (.pushRbx 32, 3) ∧
    decodeAt coreAMD64CheckECDSASignature 670 = some (.cmpByte (.reg 0) 4, 2) :=
  by decide +kernel

/-- The RBX displacement is signed. The tested unsupported registers,
widths, prefixes and truncated encodings fail to decode. -/
theorem checkerInstructions_forms :
    decodeExact [0xff, 0x73, 0x80] = some (.pushRbx (-128)) ∧
    decodeExact [0xff, 0x73, 0x7f] = some (.pushRbx 127) ∧
    decodeExact [0xff, 0x73] = none ∧ decodeExact [0xff, 0x72, 0x20] = none ∧
    decodeExact [0x48, 0xff, 0x73, 0x20] = none ∧
    decodeExact [0x3c] = none ∧ decodeExact [0x3c, 4, 0] = none ∧
    decodeExact [0xc1, 0xe9, 4] = some (.shr32 1 4) ∧
    decodeExact [0xc1, 0xe8, 3] = some (.shr32 0 3) ∧
    decodeExact [0xc1, 0xe9] = none ∧ decodeExact [0xf3, 0xa5] = none ∧
    decodeExact [0xf3, 0x49, 0xa5] = none ∧ decodeExact [0xf3, 0xf3, 0x48, 0xa5] = none ∧
    decodeExact [0xf3, 0x48, 0xa5, 0x90] = none := by decide +kernel

variable {x src dst : Word} {count i : Nat} {m : Memory} {s : State}

/-- Shifting ECX clears the high half of RCX and tracks the result's zero flag. -/
theorem shrEcx3_execute (s : State) :
    ∃ t, execute .shrEcx3 3 s = some t ∧ t.pc = s.pc + 3 ∧
      t.regs 1 = ((s.regs 1).truncate 32).zeroExtend 64 >>> 3 ∧
      t.flags = .shift (t.regs 1) ∧ t.mem = s.mem ∧
      (∀ i, i ≠ 1 → t.regs i = s.regs i) := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

/-- Each destination byte equals its corresponding initial source byte. -/
theorem copyWords_byte (m : Memory) (sep : SeparateWords src dst count) (lt : i < 8 * count) :
    copyWords m src dst count (dst + BitVec.ofNat 64 i) = m (src + BitVec.ofNat 64 i) := by
  have small : i < 2 ^ 64 := by have := sep.1; omega
  simp only [copyWords, BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, ite_eq_left lt]

/-- No byte outside the destination changes. -/
theorem copyWords_outside (outside : 8 * count ≤ (x - dst).toNat) :
    copyWords m src dst count x = m x :=
  ite_eq_right (Nat.not_lt.mpr outside)

/-- The permission check covers the full source and destination. -/
theorem repMovsq_allowed (p : Permissions) (s : State) (n : Nat) :
    Allowed p s n .repMovsq ↔ UserSpan p.readable (s.regs 6) (8 * (s.regs 1).toNat) ∧
      UserSpan p.writable (s.regs 7) (8 * (s.regs 1).toNat) := Iff.rfl

/-- Reverse copies and copies without two separate nonwrapping spans stop. -/
theorem repMovsq_stop (n : Nat) (bad : s.directionFlag = true ∨
    ¬ SeparateWords (s.regs 6) (s.regs 7) (s.regs 1).toNat) :
    execute .repMovsq n s = none := by
  rcases bad with back | apart
  · simp [execute, back]
  · simp [execute, apart]

/-- A disjoint forward copy consumes RCX and advances both pointers
by the byte count without affecting the tracked flags. -/
theorem repMovsq_forward (n : Nat) (clear : s.directionFlag = false)
    (sep : SeparateWords (s.regs 6) (s.regs 7) (s.regs 1).toNat) :
    ∃ t, execute .repMovsq n s = some t ∧ t.pc = s.pc + BitVec.ofNat 64 n ∧
      t.regs 1 = 0 ∧ t.regs 6 = s.regs 6 + BitVec.ofNat 64 (8 * (s.regs 1).toNat) ∧
      t.regs 7 = s.regs 7 + BitVec.ofNat 64 (8 * (s.regs 1).toNat) ∧
      t.flags = s.flags ∧ t.directionFlag = false ∧
      t.mem = copyWords s.mem (s.regs 6) (s.regs 7) (s.regs 1).toNat := by
  simp only [execute, ite_eq_left (And.intro clear sep)]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, clear, rfl⟩

/-- Pushing the checker field requires a full word read and a full stack write. -/
theorem pushRbx_allowed (p : Permissions) (s : State) (d : Word) :
    Allowed p s 3 (.pushRbx d) ↔
      UserSpan p.readable (s.regs 3 + d) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8 :=
  Iff.rfl

/-- The pushed word is read from the original memory even if the ranges overlap.
Only RSP changes among the registers. -/
theorem pushRbx_execute (s : State) (d : Word) :
    ∃ t, execute (.pushRbx d) 3 s = some t ∧ t.pc = s.pc + 3 ∧ t.fsBase = s.fsBase ∧
      t.regs 4 = s.regs 4 - 8 ∧ (∀ i, i ≠ 4 → t.regs i = s.regs i) ∧
      t.flags = s.flags ∧ t.directionFlag = s.directionFlag ∧
      t.mem = storeLE 8 s.mem (s.regs 4 - 8) (readLE s.mem (s.regs 3 + d) 8) ∧
      readLE t.mem (t.regs 4) 8 = readLE s.mem (s.regs 3 + d) 8 := by
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, readLE_store64 ..⟩
  intro i hi
  simp only [put_apply, ite_eq_right hi]

end BtcLean.Impl.ISA.X86
