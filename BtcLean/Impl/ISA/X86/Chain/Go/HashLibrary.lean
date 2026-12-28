import BtcLean.Impl.ISA.Symbolic.Number
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Ready
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The hash functions of btcd on x86-64

  `DoubleHashRaw` calls a closure that writes a message, and returns the double
  SHA-256 of the message. The method `BlockHash` is inlined in its callers.
  Each caller has its own copy of the closure that writes the header.

  Each field is the theorem that a proof of the machine code would give.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The addresses of the closures that write a block header. -/
def headerWriters : List Word :=
  [0x77bf00#64, 0x7a5160#64, 0x7a5460#64, 0x7bf860#64, 0x7c98c0#64, 0x7cb480#64]

/-- The hash functions. -/
structure HashLibrary (G : Program) : Prop where
  /-- `DoubleHashRaw` returns the hash of a block header on the stack. RAX
  points to the closure, which has the address of the header. -/
  headerHash : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (h : BlockHeader),
    Ready G S r m [(r 4 + 8#64, 40)] [(r 0, 16)] G.deep G.fee →
    Shown (reads G.p) 8 (r 0, 16) → readLE m (r 0) 8 ∈ headerWriters →
    HeaderAt G S (readLE m (r 0 + 8#64) 8) h →
    Leads G.p G.lib ⟨0x753d60#64, r, f, m, fs⟩
      (Returned G ⟨0x753d60#64, r, f, m, fs⟩ [(r 4 + 8#64, 40)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) h.hash.bytes)

end BtcLean.Impl.ISA.X86.Go
