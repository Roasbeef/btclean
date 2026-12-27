import BtcLean.Impl.ISA.RV64.Chain.Objects.BytesAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.RV64.Chain.Objects.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.ItemAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.OutputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.ScriptAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.Steady
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxRefAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.VectorAt

/-!
  # Transactions in the memory of Core on RV64

  Validation reads the objects that deserialization built. The predicates say
  that the memory at an address represents a value of the specification. The
  program never writes these ranges during validation. Every predicate has a
  module of its own.
-/
