import BtcLean.Impl.ISA.Core.Bip341.Move
import BtcLean.Impl.ISA.X86.CheckSchnorrRequest
import BtcLean.Impl.ISA.X86.CheckSigSpendingLater
import BtcLean.Impl.ISA.X86.CheckSigVerifierClass
import BtcLean.Impl.ISA.X86.CoreTaprootMoves

/-!
  # The objects of a Taproot spend on x86-64

  The outermost caller owns the checker, the transaction, the prepared
  hashes and the global data. The checker belongs to the generic class or to
  the class with the signature cache.

  Checked claims:
  * `Spending.classAt`: the class of the checker meets the conditions of
    CheckSchnorrSignature at each later point.
  * `Spending.idleMiss`, `Spending.idleAt`: the ranges that a lookup in the
    signature cache may change miss all other objects.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (SchnorrPlaces outputCache)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Held VerifierClass)
open BtcLean.Script (CheckContext)
open BtcLean.Serialize
open Core.Bip341 (Operands Prepared tagPrefix)
open Core.Sha (Buffered)
open Hasher (user)
open SchnorrHash (tagged)

/-- The checker of the input that `ctx` verifies and all objects behind it,
in the memory of the outermost caller. -/
structure Spending (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (P : SchnorrPlaces) (ctx : CheckContext) (input : TxIn) (out : TxOut) :
    Prop where
  /-- The checker is a caller range. -/
  checker : Caller p H S base P.this 40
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
  entry : Caller p H S base (P.table + 8#64) 8
  /-- It names the function of the class itself. -/
  method : readLE base (P.table + 8#64) 8 = coreAMD64CheckSchnorrSignatureBase
  /-- The entry for the verification is a caller range. -/
  verifyEntry : Caller p H S base (P.table + 56#64) 8
  /-- It is aligned. -/
  verifyEven : (P.table + 56#64).toNat % 8 = 0
  /-- It names the function of one of the two classes. -/
  kind : VerifierClass p H lib S base P.this (readLE base (P.table + 56#64) 8)
    coreAMD64VerifySchnorrSignatureBase coreAMD64CachingVerifySchnorrSignatureBase
    (CacheVerifySchnorr.schnorrAnswers p) ctx.cache P.idle
  /-- The transaction. -/
  transaction : Operands (Held p H base) (0#64, S.2) S.1 base P.tx P.row ctx.index ctx.tx.body input
  /-- The prepared hashes cover it. -/
  prepared : Prepared (Held p H base) (0#64, S.2) S.1 base P.data P.coin P.script ctx.index
    ctx.tx.body ctx.spentOutputs out
  /-- The code of the check is mapped. -/
  texts : CheckSchnorr.Texts p base
  /-- So is the code of libsecp256k1 with its context. -/
  secp : XOnly.Linked p base
  /-- The pointer to the context is a caller range. -/
  slot : Caller p H S base coreAMD64SecpContextSlotBase 8
  /-- So is the context. -/
  context : Caller p H S base coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size
  /-- The global context for the tag is a caller range. -/
  tagArea : Caller p H S base tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered base tagged (tagPrefix "TapSighash")

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {P Q : SchnorrPlaces} {ctx : CheckContext} {input : TxIn} {out : TxOut}
  {mine : List (Word × Nat)} {k n : Nat} {sp guard a : Word}

/-- The ranges that a lookup may change miss everything in use. -/
theorem Spending.idleMiss (spend : Spending p H lib S base P ctx input out)
    (own : H.Owned m a n) : Clear P.idle a n := fun _ mem =>
  (spend.kind.hidden.apart (r := (a, n)) own mem).reads

/-- They are writable and lie outside a block on the shared stack. -/
theorem Spending.idleAt {z : Word × Nat} (spend : Spending p H lib S base P ctx input out)
    (work : HeapWork H S base m mine k) (part : Part (sp + z.1, z.2) S) :
    ∀ r ∈ P.idle, UserSpan p.writable r.1 r.2 ∧ StackBlock.Away z sp r.1 r.2 := fun r mem =>
  ⟨spend.kind.writable r mem, ((spend.kind.hidden.apart (r := S)
    (work.owned ⟨S, List.mem_cons_self, .refl⟩) mem).symm.mono part).reads⟩

/-- The class of the checker meets the conditions of the check at each point
where the stack block of the call and the output cache lie on the shared
stack. -/
theorem Spending.classAt (spend : Spending p H lib S base P ctx input out)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k)
    (part : Part (sp + CheckSchnorr.block.1, CheckSchnorr.block.2) S)
    (own : H.Owned base guard 8) (this : Q.this = P.this) (table : Q.table = P.table)
    (idle : Q.idle = P.idle) (output : ∀ r ∈ outputCache Q.exec, Part r S) :
    CheckSchnorr.Class p lib sp guard m Q ctx.cache := by
  have clear {a : Word} {n : Nat} (own : Caller p H S base a n) :
      Clear (outputCache Q.exec) a n :=
    Clear.apart (r := (a, n)) fun q mem => (Caller.apart own).mono (output q mem)
  have same := (moves (p := p) work part).read spend.verifyEntry
  have refers {seat : Core.CacheSeat} {cache : Script.SignatureCache}
      (held : CheckSig.CacheRefers p H S base P.this seat cache) :
      CheckSchnorr.Refers p sp guard m Q seat cache := {
    linked := fun k => codeLater write work (held.linked k)
    held := this ▸ held.point work part own
    outputObject := this ▸ clear held.object
    outputContexts := clear held.contexts }
  cases spend.kind with
  | generic none quiet method => exact .generic none (by rw [table, same, method])
  | caching cache seat some quiet method held =>
    exact .caching cache seat some (idle.trans quiet) (by rw [table, same, method]) {
      refers := refers held.toCacheRefers
      lookup := held.lookup
      held := this ▸ held.point work part own
      outputTable := fun r mem => clear (held.table r mem) }
  | answered place cache none quiet method cover salts =>
    exact .answered place cache none (idle.trans quiet) (by rw [table, same, method]) cover
      (refers salts)

end BtcLean.Impl.ISA.X86.CoreTaproot
