import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The hash functions of btcd on RV64

  `DoubleHashRaw` calls a closure that writes a message, and returns the double
  SHA-256 of the message. The method `BlockHash` is inlined in its callers.
  Each caller has its own copy of the closure that writes the header.

  Each field is the theorem that a proof of the machine code would give.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The addresses of the closures that write a block header. -/
def headerWriters : List Word :=
  [0x2b7620#64, 0x2da6b0#64, 0x2daa28#64, 0x2ec4c0#64, 0x2f4488#64, 0x2f5908#64]

/-- The hash functions. -/
structure HashLibrary (G : Program) : Prop where
  /-- `DoubleHashRaw` returns the hash of a block header on the stack. X10
  points to the closure, which has the address of the header. -/
  headerHash : ∀ (S : Given) (r : Nat → Word) (m : Memory) (h : BlockHeader),
    Ready G S r m [(r 2 + 8#64, 40)] [(r 10, 16)] G.deep G.fee →
    Shown G.p.readable 8 (r 10, 16) → readLE m (r 10) 8 ∈ headerWriters →
    HeaderAt G S (readLE m (r 10 + 8#64) 8) h →
    Leads G.p G.lib ⟨0x299510#64, r, m⟩
      (Returned G ⟨0x299510#64, r, m⟩ [(r 2 + 8#64, 40)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 2 + 8#64) h.hash.bytes)

end BtcLean.Impl.ISA.RV64.Go
