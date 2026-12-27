import BtcLean.Impl.ISA.Core.CacheTableFields
import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.HasherRoutine

/-!
  # Constant words for the code of the signature cache on x86-64

  The code reads the stack guard and one word of the global offset table. No
  write of the code changes these words.

  Checked claims:
  * A constant word survives writes to the stack block and to the table.
-/

namespace BtcLean.Impl.ISA.X86.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core (CacheTable)
open Hasher (user)
open StackBlock (Away Foreign Nested Within spots)

/-- A word that the code reads and that keeps its value. -/
structure Constant (p : Permissions) (z : Word × Nat) (sp : Word) (T : CacheTable) (m : Memory)
    (a v : Word) : Prop where
  /-- It lies outside the stack block. -/
  area : Foreign (user p) z sp a 8
  /-- It misses the table. -/
  still : Clear T.moving a 8
  /-- Its value. -/
  at_ : readLE m a 8 = v

variable {p : Permissions} {z y : Word × Nat} {sp a v d : Word} {T : CacheTable}
  {m heap : Memory} {os : List (Word × Nat)}

/-- A constant word survives writes to the stack block and to the table. -/
theorem Constant.after (h : Constant p z sp T m a v)
    (keep : Changes (spots sp os ++ T.moving) m heap) (fit : Within z os) :
    Constant p z sp T heap a v :=
  { h with
    at_ := (keep.read fun r mem => (List.mem_append.mp mem).elim (h.area.2.clear fit r)
      (h.still r)).trans h.at_ }

/-- It is one for a nested call. -/
theorem Constant.nested (h : Constant p z sp T m a v) (fit : Nested z y d) :
    Constant p y (sp + d) T m a v := { h with area := h.area.nested fit }

end BtcLean.Impl.ISA.X86.CacheTables
