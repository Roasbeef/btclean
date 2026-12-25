import BtcLean.Impl.ISA.RV64.EngineTransaction
import BtcLean.Impl.ISA.RV64.FetchPrevOutFetch

/-!
  # The memory that the RV64 output lookup reads

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages

/-- A word that the constructor and its calls read, with the value `v`. -/
def Seen (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) (a v : Word) : Prop :=
  DataAccess p.readable a 8 ∧ Span live a 8 ∧ DisjointRead sp 296 a 8 ∧ readLE m a 8 = v

/-- The arguments of the lookup. The transaction has `n` inputs, and `row` is
the record of the signed one. The fetcher has the method `method`. -/
structure LookupInput (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory)
    (r : Nat → Word) (n rows row method : Word) : Prop where
  /-- There is a fetcher. -/
  some : r 9 ≠ 0
  /-- The type of the table entries. -/
  type : Loaded live sp m btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType
    (Span p.readable btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType.size)
  /-- The number of inputs. -/
  count : readLE m (r 13 + 16) 8 = n
  /-- The table fits in memory. -/
  few : n.toNat < 2 ^ 60
  /-- The index names an input. -/
  inside : (r 14).toNat < n.toNat
  /-- The list of the inputs. -/
  table : readLE m (r 13 + 8) 8 = rows
  /-- The record of the input. -/
  entry : Seen p live sp m (rows + r 14 <<< 3) row
  /-- The outpoint is at its start. -/
  point : Span p.readable row 36 ∧ row.toNat % 4 = 0 ∧ Span live row 36 ∧ DisjointRead sp 296 row 36
  /-- The method of the fetcher. -/
  slot : Seen p live sp m (r 9 + 24) method

end BtcLean.Impl.ISA.RV64.NewEngine
