import BtcLean.Impl.ISA.Core.Area
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Memory permissions for the RV64 GetScriptOp parser

  The reader fetches length bytes separately and reconstructs a
  two- or four-byte length in its naturally aligned scratch space.
  The script itself can start at any byte address.

  Checked claims:
  * Script bytes and scratch stores are permitted at bounded offsets.
  * Both scratch reloads are naturally aligned and readable.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core

/-- The script, cursor, opcode and 24-byte scratch area have the
permissions required to parse a token. -/
structure ParseAccess (perm : Permissions) (w : Area) (p : Word) (n : Nat) : Prop where
  /-- Every byte in the remaining script is readable. -/
  script : Span perm.readable p n
  /-- The iterator is a readable pointer. -/
  iter : DataAccess perm.readable w.iter 8
  /-- The reader can advance the iterator. -/
  advance : DataAccess perm.writable w.iter 8
  /-- The opcode field can hold a four-byte result. -/
  publish : DataAccess perm.writable w.dst 4
  /-- The length reloads are within the readable frame. -/
  read : Span perm.readable w.sp 24
  /-- The temporary bytes are writable. -/
  write : Span perm.writable w.sp 24
  /-- The scratch area starts on a word boundary. -/
  aligned : w.sp.toNat % 8 = 0

variable {perm : Permissions} {w : Area} {p off : Word} {n : Nat}

/-- The reader may load any byte within the script. -/
theorem ParseAccess.byte (h : ParseAccess perm w p n) (i : Nat) (fit : i + 1 ≤ n) :
    DataAccess perm.readable (p + BitVec.ofNat 64 i) 1 :=
  ⟨Nat.mod_one _, h.script.field i 1 fit⟩

/-- A byte store within the scratch area is permitted. -/
theorem ParseAccess.store (h : ParseAccess perm w p n) (fit : off.toNat + 1 ≤ 24) :
    DataAccess perm.writable (w.sp + off) 1 :=
  Spend.rvSlot h.write h.aligned fit (by decide) (Nat.mod_one _)

/-- A two-byte length can be reloaded at stack offset 18. -/
theorem ParseAccess.half (h : ParseAccess perm w p n) :
    DataAccess perm.readable (w.sp + 18) 2 := by
  refine ⟨?_, h.read.field 18 2 (by decide)⟩
  have := h.aligned
  have bound := h.read.1
  rw [BitVec.toNat_add, show (18 : Word).toNat = 18 by decide,
    Nat.mod_eq_of_lt (show w.sp.toNat + 18 < 2 ^ 64 by omega)]
  omega

/-- A four-byte length can be reloaded at stack offset 20. -/
theorem ParseAccess.full (h : ParseAccess perm w p n) :
    DataAccess perm.readable (w.sp + 20) 4 :=
  Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.GetOp
