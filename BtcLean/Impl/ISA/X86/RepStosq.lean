import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.EvalImages

/-!
  # Forward REP STOSQ on x86-64

  The SysV path clears the SHA context with a repeated eight-byte
  store. Its address and count are 64-bit registers. The checked
  instruction covers the full range, including the final byte.

  Checked claims:
  * The linked three-byte instruction decodes without consuming
    its successor. Unsupported widths and prefix forms fail.
  * A forward store writes exactly RCX copies of RAX. It consumes
    RCX, advances RDI by eight bytes per word and preserves flags.
  * A set direction flag or a wrapping range stops execution.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The DF bit lies after every GPR and every pair of XMM words. -/
theorem dfSlot_separate {i : Nat} (reg : i < 16) :
    i < dfSlot ∧ 16 + 2 * i < dfSlot ∧ 17 + 2 * i < dfSlot := by
  unfold dfSlot
  omega

set_option maxRecDepth 65536 in
/-- The linked context fill has the F3 48 AB encoding and length
three. Without REX.W the fill has doublewords. The decoder rejects bytes,
a duplicate prefix, a truncated encoding and a different REX variant. -/
theorem repStosq_decode :
    decodeAt coreAMD64EvalScript 9537 = some (.repStosq, 3) ∧
    decodeExact [0xf3, 0x48, 0xab] = some .repStosq ∧
    decodeExact [0xf3, 0xab] = some .repStosd ∧
    decodeExact [0xf3, 0x48, 0xaa] = none ∧
    decodeExact [0xf3, 0x49, 0xab] = none ∧
    decodeExact [0xf3, 0xf3, 0x48, 0xab] = none ∧
    decodeExact [0xf3, 0x48] = none ∧ decodeExact [0xf3, 0x48, 0xab, 0x90] = none :=
  by decide +kernel

variable {x dst v : Word} {count i : Nat} {m : Memory} {s : State}

/-- Each full word in the destination reads back as the original RAX. -/
theorem repeatWord_read (m : Memory) (v : Word) (fits : dst.toNat + 8 * count ≤ 2 ^ 64)
    (lt : i < count) :
    readLE (repeatWord m dst count v) (dst + BitVec.ofNat 64 (8 * i)) 8 = v := by
  let a := dst + BitVec.ofNat 64 (8 * i)
  have same (j : Nat) (hj : j < 8) :
      repeatWord m dst count v (a + BitVec.ofNat 64 j) =
        storeLE 8 m a v (a + BitVec.ofNat 64 j) := by
    have off : (a + BitVec.ofNat 64 j - dst).toNat = 8 * i + j := by
      unfold a
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have loc : (a + BitVec.ofNat 64 j - a).toNat = j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [repeatWord, storeLE, off, loc, ite_eq_left hj,
      ite_eq_left (by omega : 8 * i + j < 8 * count), show (8 * i + j) % 8 = j by omega]
  apply Eq.trans _ (readLE_store64 m a v)
  suffices ∀ n, n ≤ 8 →
      readLE (repeatWord m dst count v) a n = readLE (storeLE 8 m a v) a n from
    this 8 (le_refl _)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro h
    rw [readLE, readLE, ih (by omega), same n h]

/-- Bytes outside the repeated stores are unchanged. -/
theorem repeatWord_outside (outside : 8 * count ≤ (x - dst).toNat) :
    repeatWord m dst count v x = m x :=
  ite_eq_right (Nat.not_lt.mpr outside)

/-- A zero count leaves every byte untouched. -/
theorem repeatWord_zero (m : Memory) (dst v : Word) : repeatWord m dst 0 v = m := by
  funext x
  exact repeatWord_outside (by simp)

/-- A reverse string operation has no modeled successor. -/
theorem repStosq_reverse (n : Nat) (back : s.directionFlag = true) :
    execute .repStosq n s = none := by simp [execute, back]

/-- Repeating beyond the end of the address space has no modeled successor. -/
theorem repStosq_overflow (n : Nat) (wrap : 2 ^ 64 < (s.regs 7).toNat + 8 * (s.regs 1).toNat) :
    execute .repStosq n s = none := by
  simp only [execute]
  exact ite_eq_right (fun h => Nat.not_le.mpr wrap h.2)

/-- The complete writable range and clear DF permit the forward
operation, preserving the source register and all tracked flags. -/
theorem repStosq_forward {p : Permissions} {n : Nat}
    (clear : s.directionFlag = false) (allowed : Allowed p s n .repStosq) :
    ∃ t, execute .repStosq n s = some t ∧ t.pc = s.pc + BitVec.ofNat 64 n ∧
      t.regs 1 = 0 ∧ t.regs 7 = s.regs 7 + BitVec.ofNat 64 (8 * (s.regs 1).toNat) ∧
      t.regs 0 = s.regs 0 ∧ t.flags = s.flags ∧ t.directionFlag = false ∧
      t.mem = repeatWord s.mem (s.regs 7) (s.regs 1).toNat (s.regs 0) := by
  have fit : (s.regs 7).toNat + 8 * (s.regs 1).toNat ≤ 2 ^ 64 := allowed.1
  simp only [execute, ite_eq_left (And.intro clear fit)]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, clear, rfl⟩

end BtcLean.Impl.ISA.X86
