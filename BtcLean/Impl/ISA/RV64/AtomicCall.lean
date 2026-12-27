import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # The instruction amoadd.w.aqrl as a call on RV64

  The machine of these proofs runs one goroutine and does not have the atomic
  instructions. A run stops at such an instruction like at a call. This module
  gives its encoding and says when the program may execute it.

  Checked claims:
  * The encoding agrees with the two instructions in the linked code of the
    signature cache.
  * The memory at the program counter names the registers of the instruction.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State reg)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The instruction word of `amoadd.w.aqrl rd, rt, (rs)`. -/
def atomicWord (rd rs rt : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x0600202f + rt * 0x100000 + rs * 0x8000 + rd * 0x80)

/-- The bytes of an instruction word. -/
def wordBytes (w : BitVec 32) : Array (BitVec 8) :=
  #[w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- The bytes of `amoadd.w.aqrl rd, rt, (rs)`. -/
def atomicAdd (rd rs rt : Nat) : Array (BitVec 8) := wordBytes (atomicWord rd rs rt)

/-- Execution is at an atomic addition of register `rt` to the word at the
address in register `rs`, which the program may read and write. -/
structure AtomicCall (p : Permissions) (rd rs rt : Nat) (s : State) : Prop where
  /-- The three register numbers have five bits. -/
  small : rd < 32 ∧ rs < 32 ∧ rt < 32
  /-- The instruction is in memory. -/
  code : Mapped s.pc (atomicAdd rd rs rt) s.mem
  /-- It is executable. -/
  text : TextAccess p s.pc 4
  /-- The counter can be read. -/
  read : DataAccess p.readable (reg s.regs rs) 4
  /-- The counter can be written. -/
  write : DataAccess p.writable (reg s.regs rs) 4

/-- The two instructions of the signature cache: one takes the lock for
reading, and one releases it. -/
theorem atomicAdd_code : atomicAdd 31 5 6 = #[0xaf, 0xaf, 0x62, 0x06] ∧
    atomicAdd 31 6 5 = #[0xaf, 0x2f, 0x53, 0x06] := by decide

/-- Memory holds one instruction word at an address. -/
theorem wordBytes_unique {a : Word} {m : Memory} {v w : BitVec 32}
    (h : Mapped a (wordBytes v) m) (k : Mapped a (wordBytes w) m) : v = w := by
  have b0 := (h 0 (by exact Nat.zero_lt_succ 3)).symm.trans (k 0 (by exact Nat.zero_lt_succ 3))
  have b1 := (h 1 (show 1 < 4 by decide)).symm.trans (k 1 (show 1 < 4 by decide))
  have b2 := (h 2 (show 2 < 4 by decide)).symm.trans (k 2 (show 2 < 4 by decide))
  have b3 := (h 3 (show 3 < 4 by decide)).symm.trans (k 3 (show 3 < 4 by decide))
  simp only [wordBytes, List.getElem!_toArray, List.getElem!_cons_zero, List.getElem!_cons_succ]
    at b0 b1 b2 b3
  bv_decide

/-- The memory at the counter names the registers of the instruction. -/
theorem AtomicCall.unique {p : Permissions} {rd rs rt rd' rs' rt' : Nat} {s : State}
    (h : AtomicCall p rd rs rt s) (k : AtomicCall p rd' rs' rt' s) :
    rd = rd' ∧ rs = rs' ∧ rt = rt' := by
  have eq := congrArg BitVec.toNat (wordBytes_unique h.code k.code)
  have := h.small
  have := k.small
  simp only [atomicWord, BitVec.toNat_ofNat] at eq
  omega

end BtcLean.Impl.ISA.RV64
