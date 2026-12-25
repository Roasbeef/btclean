import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.ISA.Spend.BodyRanges

/-!
  # The words of the transaction that a timelock opcode reads

  OP_CHECKLOCKTIMEVERIFY reads the lock time of the transaction and the
  sequence number of the selected input. OP_CHECKSEQUENCEVERIFY reads the
  version instead of the lock time. The engine holds a copy of the header of
  the transaction, with the same layout on both architectures.
-/

namespace BtcLean.Impl.ISA.Handler

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (DataAccess Permissions)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm` checks input `i` of a transaction with this lock time,
this version and this sequence number of the input. -/
structure TimeWords (p : Permissions) (m : Memory) (vm : Word) (i lock version sequence : Nat) :
    Prop where
  /-- The lock time. -/
  lock : DataAccess p.readable (vm + 64) 4 ∧ readLE m (vm + 64) 4 = word lock ∧ lock < 2 ^ 32
  /-- The version. -/
  version : DataAccess p.readable (vm + 8) 4 ∧ readLE m (vm + 8) 4 = word version ∧
    version < 2 ^ 32
  /-- The table of inputs. -/
  table : DataAccess p.readable (vm + 16) 8
  /-- The number of inputs. -/
  count : DataAccess p.readable (vm + 24) 8 ∧ i < (readLE m (vm + 24) 8).toNat
  /-- The index of the input. -/
  index : DataAccess p.readable (vm + 72) 8 ∧ readLE m (vm + 72) 8 = word i
  /-- The entry of the table. -/
  entry : DataAccess p.readable (readLE m (vm + 16) 8 + word (8 * i)) 8
  /-- The sequence number. -/
  sequence : DataAccess p.readable (TxRead.entry m (vm + 16) i + 88) 4 ∧
    readLE m (TxRead.entry m (vm + 16) i + 88) 4 = word sequence ∧ sequence < 2 ^ 32

end BtcLean.Impl.ISA.Handler
