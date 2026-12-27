import BtcLean.Impl.ISA.RV64.SigCacheChecks

/-!
  # What the Taproot callers of CheckSignature need on RV64

  The Taproot verifier describes its Schnorr check in a record whose signature
  for the cache is the whole witness signature, with or without its hash type
  byte. The verifier parses the key and the signature first, so the key has 32
  bytes and the signature is the first 64 bytes of the one for the cache. A hit
  of the cache then stands for this check.

  `TapChecks` states, for a BIP340 check, that every call with a cache that `C`
  allows returns the verdict.

  Checked claims:
  * Without a cache the Schnorr calls give the contract.
  * With a cache that finds only checks that pass, they give it for 160 bytes
    of stack more than the cache needs, and for two fees of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Taproot (Judged)
open BtcLean.Impl.ISA.RV64.WitnessVerify (linkedMore)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (SchnorrRecord)
open BtcLean.Impl.ISA.X86.SigCache (Valid)

/-- Method tables stay in place, and a valid cache of the type assertion stays
valid. -/
def Records (p : Permissions) (H : GoHeap) (m heap : Memory) : Prop :=
  (∀ tab, writerAssert.Table p H m tab → writerAssert.Table p H heap tab) ∧
    (writerAssert.Cached p H m → writerAssert.Cached p H heap)

/-- Every effect of Go code keeps these records. -/
theorem records_carry (p : Permissions) (H : GoHeap) : Carries p H (Records p H) :=
  ⟨fun e => ⟨e.tables, e.cached⟩, fun a b =>
    ⟨fun tab t => b.1 tab (a.1 tab t), fun c => b.2 (a.2 c)⟩⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {D dc e most fee feeC : Nat}
  {I : Word → Prop} {s : State} {key sig whole hash : List UInt8}

/-- Every run of CheckSignature with a cache that finds only checks that pass
returns the BIP340 verdict for a Schnorr check. The record also holds the
signature for the cache, whose first 64 bytes are the signature, and the key
has 32 bytes. -/
theorem schnorr_run
    (check : Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (verify : Linked p I s.mem (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify))
    (calls : SchnorrCalls p lib H e most fee)
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 160 + dc ≤ D ∧ 240 + e ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (cache : Cache p lib H dc feeC I s.mem (s.regs 10)) (nonzero : s.regs 10 ≠ 0)
    (moves : Moves p lib) (move : MoveCode p I s.mem)
    (record : SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key sig hash)
    (forCache : SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 11 + 56) whole)
    (xonly : key.length = 32) (part : whole.take 64 = sig)
    (short : key.length ≤ most ∧ sig.length ≤ most) (digest : hash.length = 32)
    (full : key.length = 32 → readLE s.mem (s.regs 11 + 8) 8 ≠ 0)
    (room : feeC + fee + feeC ≤ H.room s.mem) :
    Served p lib (Judged p H (feeC + fee + feeC) (Secp256k1.Schnorr.verify key hash sig) s) s := by
  refine (dispatch_run (v := Secp256k1.Schnorr.verify key hash sig) (records_carry p H)
    check code frame cached (dv := e + 80) (by omega) pc even cache nonzero moves move.1 move.2
    ⟨record.aligned, record.span, record.key, forCache, record.hash⟩ digest
    (fun t en at_ cached room => ?_) (fun valid => ?_) room).bind
    fun t ⟨back, bit, spent, keeps⟩ => .done ⟨back, by rw [bit]; split <;> rfl,
      ⟨spent.grown, spent.kept, keeps.1, keeps.2⟩⟩
  · have f := en.frame
    refine (Taproot.kindRun (linkedMore code (fun _ => id) f.same)
      (linkedMore verify (fun _ => id) f.same) calls (f.enter le_rfl (Nat.zero_le _)).rebase cached
      (show e + 80 ≤ e + 80 from le_rfl) en.pc en.even
      (by rw [at_]; exact record.kept fun x h => f.same x h.2) short digest
      (by
        rw [at_]
        exact fun size => (f.read ((record.span.field 8 8 (by decide)).mono
          fun _ h => h.2)).trans_ne (full size)) room).bind
      fun w ⟨back, bit, effect⟩ =>
        .done ⟨back, bit, effect.spent, effect.tables, effect.cached⟩
  unfold Valid at valid
  rwa [ite_eq_left xonly, part] at valid

/-- CheckSignature, called with a cache that `C` allows and a Schnorr record,
returns the BIP340 verdict. With a cache memmove is linked, the record also
holds the signature for the cache, whose first 64 bytes are the signature, and
the key has 32 bytes. The call has at least `depth` bytes of stack and takes at
most `fee` from the heap. -/
def TapChecks (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (C : (Word → Prop) → Memory → Word → Prop) : Prop :=
  ∀ (I : Word → Prop) (s : State) (key sig hash : List UInt8) (D : Nat),
    Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature) →
    Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck) →
    Linked p I s.mem (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify) →
    GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem → depth ≤ D →
    writerAssert.Cached p H s.mem → s.pc = btcdRV64CheckSignatureBase →
    s.regs 1 &&& ~~~1 = s.regs 1 → C I s.mem (s.regs 10) →
    SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key sig hash →
    (s.regs 10 ≠ 0 → MoveCode p I s.mem ∧ ∃ whole,
      SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 11 + 56) whole ∧ key.length = 32 ∧
        whole.take 64 = sig) →
    key.length ≤ most ∧ sig.length ≤ most → hash.length = 32 →
    (key.length = 32 → readLE s.mem (s.regs 11 + 8) 8 ≠ 0) → fee ≤ H.room s.mem →
    Served p lib (Judged p H fee (Secp256k1.Schnorr.verify key hash sig) s) s

/-- Without a cache the Schnorr calls give the contract. -/
theorem tapChecks_nil (calls : SchnorrCalls p lib H e most fee) :
    TapChecks p lib H (e + 104) most fee fun _ _ sc => sc = 0 :=
  fun _ _ _ _ _ _ check code verify frame deep cached pc even none record _ short digest full
    room => Taproot.checkRun check code verify calls frame cached deep pc even none record short
      digest full room

/-- With a cache that finds only checks that pass, the Schnorr calls, memmove
and the contracts of the cache give the contract, for any such cache and also
without one. -/
theorem tapChecks_held (calls : SchnorrCalls p lib H e most fee) (moves : Moves p lib) :
    TapChecks p lib H (240 + dc + e) most (feeC + fee + feeC) (Held p lib H dc feeC) :=
  fun _ _ _ _ _ _ check code verify frame deep cached pc even cache record facts short digest full
    room => by
    rcases cache with none | ⟨nonzero, cache⟩
    · exact (Taproot.checkRun check code verify calls frame cached (by omega) pc even none record
        short digest full (by omega)).bind fun t ⟨back, bit, effect⟩ =>
          .done ⟨back, bit, effect.weaken (by omega)⟩
    obtain ⟨move, whole, forCache, xonly, part⟩ := facts nonzero
    exact schnorr_run check code verify calls frame cached (by omega) pc even cache nonzero moves
      move record forCache xonly part short digest full room

end BtcLean.Impl.ISA.RV64.SigCache
