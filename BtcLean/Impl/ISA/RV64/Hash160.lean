import BtcLean.Impl.ISA.RV64.Hash160Call
import BtcLean.Impl.ISA.RV64.Hash160Reply
import BtcLean.Impl.ISA.RV64.Served

/-!
  # scriptcrypto.Hash160 called from RV64 code

  The contract says that the linked routine returns HASH160 of its argument. It
  is an assumption about SHA-256, RIPEMD-160 and the Go runtime below it.

  Checked claims:
  * From the entry of Hash160, a run continues from every return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State)

/-- The library serves the call when there is enough stack and heap. -/
structure Hashes160 (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ bytes s, Hash160Call p H bytes depth s → fee ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ bytes s, Hash160Call p H bytes depth s → fee ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns the digest. -/
  effect : ∀ bytes s t, Hash160Call p H bytes depth s → lib.reply s t →
    Hash160Reply H bytes fee s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}
  {bytes : List UInt8} {depth fee : Nat}

/-- A run at the entry of Hash160 continues from every return. -/
theorem Hashes160.enter (hash : Hashes160 p lib H depth fee) (call : Hash160Call p H bytes depth s)
    (room : fee ≤ H.room s.mem)
    (next : ∀ t, Hash160Reply H bytes fee s t → Served p lib post t) : Served p lib post s :=
  .call (hash.ready bytes s call room) (hash.some bytes s call room) fun t reply =>
    next t (hash.effect bytes s t call reply)

end BtcLean.Impl.ISA.RV64
