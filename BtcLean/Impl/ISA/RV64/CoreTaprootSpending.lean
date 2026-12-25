import BtcLean.Impl.ISA.RV64.CheckSchnorrRequest
import BtcLean.Impl.ISA.RV64.CoreHashHeld
import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # The objects of a Taproot spend at a later point on RV64

  The outermost caller owns the checker, the transaction, the prepared
  hashes and the global data. VerifyScript and its callees change only
  their stack and new storage, so these objects are the same at each
  signature check.

  Checked claims:
  * `moves`: every range of the caller has its bytes at the later point and
    lies outside each block of the shared stack.
  * `codeLater`: linked code is intact at the later point.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (SpendContext)
open BtcLean.Serialize
open Core.Bip341 (Operands Prepared tagPrefix)
open Core.Sha (Buffered)
open CoreSpend (Data Held HeldRange HashHeld writeApart)
open SchnorrHash (tagContext)

/-- The checker of the input that `ctx` verifies and all objects behind it,
in the memory of the outermost caller. -/
structure Spending (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (P : SchnorrPlaces) (ctx : SpendContext) (input : TxIn) (out : TxOut) : Prop where
  /-- The checker is a caller range. -/
  checker : HeldRange p H S base P.this 40
  /-- It is aligned. -/
  checkerEven : P.this.toNat % 8 = 0
  /-- It starts with the address of the virtual table. -/
  first : readLE base P.this 8 = P.table
  /-- The transaction. -/
  body : readLE base (P.this + 8#64) 8 = P.tx
  /-- The index of the input. -/
  index : (readLE base (P.this + 20#64) 4).truncate 32 = BitVec.ofNat 32 ctx.index
  /-- The prepared hashes. -/
  data : readLE base (P.this + 32#64) 8 = P.data
  /-- They are present. -/
  present : P.data ≠ 0
  /-- The entry for the Schnorr check is a caller range. -/
  entry : HeldRange p H S base (P.table + 8#64) 8
  /-- It is aligned. -/
  entryEven : (P.table + 8#64).toNat % 8 = 0
  /-- It names the function of the class itself. -/
  method : readLE base (P.table + 8#64) 8 = coreRV64CheckSchnorrSignatureBase
  /-- The entry for the verification is a caller range. -/
  verifyEntry : HeldRange p H S base (P.table + 56#64) 8
  /-- It is aligned. -/
  verifyEven : (P.table + 56#64).toNat % 8 = 0
  /-- It names the function of the class itself. -/
  verify : readLE base (P.table + 56#64) 8 = coreRV64VerifySchnorrSignatureBase
  /-- The transaction. -/
  transaction : Operands (Held p H base) (0#64, S.2) S.1 base P.tx P.row ctx.index ctx.tx.body input
  /-- The prepared hashes cover it. -/
  prepared : Prepared (Held p H base) (0#64, S.2) S.1 base P.data P.coin P.script ctx.index
    ctx.tx.body ctx.spentOutputs out
  /-- The code of the check is mapped. -/
  texts : CheckSchnorr.Texts p base
  /-- So is the code of libsecp256k1 with its context. -/
  secp : XOnly.Linked p base
  /-- The entry of the global offset table is a caller range. -/
  table : HeldRange p H S base coreRV64SecpContextGOTBase 8
  /-- So is the pointer to the context. -/
  slot : HeldRange p H S base coreRV64SecpContextSlotBase 8
  /-- So is the context. -/
  context : HeldRange p H S base coreRV64SecpContextBase coreRV64SecpContextLoaded.size
  /-- The global context for the tag is a caller range. -/
  tagArea : HeldRange p H S base tagContext 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered base tagContext (tagPrefix "TapSighash")
  /-- The constants of the digest function. -/
  constants : HashHeld p H S base

variable {p : Permissions} {H : Heap (Data p)} {S z : Word × Nat} {base m : Memory} {sp a : Word}
  {mine : List (Word × Nat)} {k n : Nat} {code : Array (BitVec 8)}

/-- A caller range is apart from the shared stack. -/
theorem HeldRange.apart (own : HeldRange p H S base a n) : Apart S (a, n) := by
  have := Apart.of_reads (r := (a, n)) own.2
  rwa [BitVec.add_zero] at this

/-- Every caller range has its bytes at a later point and lies outside each
block on the shared stack. -/
theorem moves (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base p.readable z sp m :=
  ⟨fun _ _ own => ⟨⟨own.1.1, fun i lt => (own.1.2 i lt).1⟩,
      ((HeldRange.apart own).mono part).reads⟩, fun a own => by
    have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
    simpa using work.keeps.byte taken (Clear.single (HeldRange.apart own).reads)
      (Nat.lt_succ_self 0)⟩

/-- Linked code is intact at a later point. -/
theorem codeLater (write : Span p.writable S.1 S.2) (work : HeapWork H S base m mine k)
    (h : Mapped a code base ∧ TextAccess p a code.size) :
    Mapped a code m ∧ TextAccess p a code.size :=
  ⟨work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (h.2.2.2 i lt) (H.usable _ _ free).2)
    (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact writeApart write h.2.2) h.1, h.2⟩

end BtcLean.Impl.ISA.RV64.CoreTaproot
