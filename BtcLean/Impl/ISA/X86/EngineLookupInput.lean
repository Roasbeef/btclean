import BtcLean.Impl.ISA.X86.EngineTransaction
import BtcLean.Impl.ISA.X86.FetchPrevOutFetch

/-!
  # The memory that the x86-64 output lookup reads

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages

/-- A word that the constructor and its calls read, with the value `v`. -/
def Seen (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) (a v : Word) : Prop :=
  UserSpan p.readable a 8 ∧ Span live a 8 ∧ DisjointRead sp 296 a 8 ∧ readLE m a 8 = v

/-- The arguments of the lookup. The transaction has `n` inputs, and `row` is
the record of the signed one. The fetcher is the interface value of `itab` and
`obj`, which the caller passed on the stack. Its method is `method`. -/
structure LookupInput (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory)
    (r : Nat → Word) (n rows row itab obj method : Word) : Prop where
  /-- There is a fetcher. -/
  some : itab ≠ 0
  /-- The two words of the fetcher. -/
  fetcher : readLE m (sp + 208#64) 8 = itab ∧ readLE m (sp + 216#64) 8 = obj
  /-- The type of the table entries. -/
  type : Loaded live sp m btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType
    (UserSpan p.readable btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType.size)
  /-- The number of inputs. -/
  count : readLE m (r 7 + 16) 8 = n
  /-- The table fits in memory. -/
  few : n.toNat < 2 ^ 60
  /-- The index names an input. -/
  inside : (r 6).toNat < n.toNat
  /-- The list of the inputs. -/
  table : readLE m (r 7 + 8) 8 = rows
  /-- The record of the input. -/
  entry : Seen p live sp m (rows + r 6 <<< 3) row
  /-- The outpoint is at its start. -/
  point : UserSpan p.readable row 36 ∧ Span live row 36 ∧ DisjointRead sp 296 row 36
  /-- The method of the fetcher is a user address. -/
  slot : Seen p live sp m (itab + 24) method ∧ method.toNat < 2 ^ 47

end BtcLean.Impl.ISA.X86.NewEngine
