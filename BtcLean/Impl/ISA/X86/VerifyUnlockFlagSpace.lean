import BtcLean.Impl.ISA.X86.VerifyUnlockFlagSelect

/-!
  # Three reserved allocations for a two-item saved stack

  A 48-byte vector and two 1,024-byte slots occupy a gap
  between the reader pool and the signature buffer. The active
  array, both of its payloads and the caller precede that gap.

  Checked claims:
  * The header span and both bounded payloads are fresh in allocation order.
  * The entire incoming stack and the private counter remain live.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open Core.SequencePool (headers Earlier)
open GetOp (UserPermit)

namespace Backup

/-- The saved copy has two 24-byte headers. -/
def vector : Word := 0x4580000

/-- The destination register identifies which payload call is active. -/
def cursor (second : Bool) : Word := if second then vector + 24 else vector

/-- Two disjoint slots hold the copied signature and key. -/
def buffer (second : Bool) : Word := if second then 0x4580800 else 0x4580400

/-- Keep all lower allocations, the later signature region and the private counter. -/
def occupied (dst x : Word) : Prop := x.toNat < dst.toNat ∨ 0x4581000 ≤ x.toNat

/-- A fresh interval supplies both user permissions and the required alignment. -/
def Fresh (dst : Word) (n : Nat) : Prop :=
  Core.Heap.Fresh (occupied dst) (UserPermit permissions.readable)
    (UserPermit permissions.writable) 0 0 dst n

private theorem grant {dst : Word} {n : Nat}
    (start : 0x4580000 ≤ dst.toNat) (endAt : dst.toNat + n ≤ 0x4581000)
    (align : dst.toNat % 16 = 0) : Fresh dst n := by
  apply Core.SequencePool.space access (by omega) (by omega) align
  intro x lo hi
  unfold occupied
  omega

/-- The saved header array occupies exactly 48 fresh bytes. -/
theorem vectorFresh : Fresh vector 48 := grant (by decide) (by decide) (by decide)

/-- Either payload request receives a fresh contiguous slot. -/
theorem bufferFresh (second : Bool) {n : Nat} (small : n ≤ 520) : Fresh (buffer second) n := by
  cases second <;> apply grant (by decide) _ (by decide)
  · change 0x4580400 + n ≤ _
    omega
  change 0x4580800 + n ≤ _
  omega

/-- The incoming caller, active vector, both live payloads and the
private counter lie outside the fresh vector and both payload slots. -/
theorem before (h : FlagStack flags signature key ptr address m t)
    {dst : Word} (later : vector.toNat ≤ dst.toNat) {x : Word}
    (active : Core.StackItems.withRegion
      (Core.StackItems.withItems live [(ptr, signature), (address, key)]) (headers 2) 48 x ∨
      (x - tag).toNat < 8) : occupied dst x := by
  change 0x4580000 ≤ dst.toNat at later
  rcases active with (old | vec) | privateWord
  · have cap := h.earlier x old
    change x.toNat < 0x4000000 + 1024 * 2 at cap
    exact .inl (by omega)
  · have b := Core.SequencePool.region (pointer := headers 2) (n := 48) (by decide) vec
    change 0x4200040 ≤ x.toNat ∧ x.toNat < 0x4200040 + 48 at b
    exact .inl (by omega)
  have b := Core.SequencePool.region (pointer := tag) (n := 8) (by decide) privateWord
  exact .inr (le_trans (by decide : 0x4581000 ≤ tag.toNat) b.1)

/-- Both payload allocations preserve the entire new header array. -/
theorem afterVector (second : Bool) {x : Word} (byte : (x - vector).toNat < 48) :
    occupied (buffer second) x := by
  have b := Core.SequencePool.region (pointer := vector) (n := 48) (by decide) byte
  exact .inl (lt_of_lt_of_le b.2 (by cases second <;> decide))

/-- The entire earlier payload remains live when allocating the second one. -/
theorem afterFirst {n : Nat} (size : n ≤ 520) {x : Word}
    (byte : (x - buffer false).toNat < n) : occupied (buffer true) x := by
  have b := Core.SequencePool.region (pointer := buffer false) (n := 520)
    (by decide) (lt_of_lt_of_le byte size)
  exact .inl (lt_of_lt_of_le b.2 (by decide))

end Backup

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
