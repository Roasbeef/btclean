import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # The write barrier for a whole object

  Go notes all pointers of an object before it copies another object there. The field is
  the theorem that a proof of the machine code of the function would give. The address is
  the one of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function that notes the pointers of an object. -/
structure BulkBarrier (G : Program) : Prop where
  /-- `bulkBarrierPreWrite` notes the pointers in the first X12 bytes of the objects at X10
  and X11. X13 has their type. -/
  note : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n k : Nat),
    Ready G S r m [(r 2 + 8#64, 32)] [(r 10, n), (r 11, n)] G.deep 0 →
    Within S.I (r 13, 48) → readLE S.start (r 13) 8 = BitVec.ofNat 64 n →
    r 12 = BitVec.ofNat 64 k → k ≤ n → k % 8 = 0 → n ≤ 4096 →
    Shown G.p.readable 8 (r 10, n) → Shown G.p.readable 8 (r 11, n) →
    Leads G.p G.lib ⟨0x2a870#64, r, m⟩
      (Returned G ⟨0x2a870#64, r, m⟩ [(r 2 + 8#64, 32)] 0 fun _ _ => True)

end BtcLean.Impl.ISA.RV64.Go
