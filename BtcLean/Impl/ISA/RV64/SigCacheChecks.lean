import BtcLean.Impl.ISA.RV64.SigCacheDispatch
import BtcLean.Impl.ISA.RV64.WitnessSigCheck

/-!
  # What the ECDSA callers of CheckSignature need on RV64

  The callers of CheckSignature in btcd pass the signature cache of the engine.
  `Checks` states, for an ECDSA check, that every call with a cache that `C`
  allows returns the verdict. The caches that `C` allows may depend on the
  inputs and the memory at the call. A caller proved from `Checks` covers a
  call without a cache and one with a cache at once.

  A cache entry stands for a BIP340 check when its key has 32 bytes. The ECDSA
  callers in btcd parse the key first, so their key never has this length, and
  a hit of the cache stands for an ECDSA check that passed.

  Checked claims:
  * Without a cache the needs of ecdsaVerify give the contract.
  * With a cache that finds only checks that pass, they give it for 160 bytes
    of stack more than the cache needs, and for two fees of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.HashSet (moveJump)
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaGiven EcdsaRecord Replied linkedMore)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.SigCache (Valid)

/-- The code of memmove and of the trampoline to it is linked. -/
def MoveCode (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove) ∧ Linked p I start moveJump

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {D dc feeC : Nat}
  {I : Word → Prop} {s : State} {key der hash : List UInt8}

/-- Every run of CheckSignature with a cache that finds only checks that pass
returns the verdict of an ECDSA check. The record names the signature again as
the one for the cache, and the key does not have 32 bytes. -/
theorem ecdsa_run
    (check : Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (given : EcdsaGiven p lib I H V s.mem)
    (frame : GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 160 + dc ≤ D ∧ 240 + V.depth ≤ D)
    (pc : s.pc = btcdRV64CheckSignatureBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (cache : Cache p lib H dc feeC I s.mem (s.regs 10)) (nonzero : s.regs 10 ≠ 0)
    (moves : Moves p lib) (move : MoveCode p I s.mem)
    (record : EcdsaRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key der hash)
    (again : SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 11 + 56) der)
    (parses : key.length ≠ 32) (short : key.length ≤ 520 ∧ der.length < 520)
    (digest : hash.length = 32) (room : feeC + V.fee + feeC ≤ H.room s.mem) :
    Served p lib (Replied H (feeC + V.fee + feeC)
      (Secp256k1.Ecdsa.verifyEncoded false key der hash) s) s := by
  refine (dispatch_run (T := fun _ _ => True)
    (v := Secp256k1.Ecdsa.verifyEncoded false key der hash)
    ⟨fun _ => trivial, fun _ _ => trivial⟩ check code
    frame cached (dv := 80 + V.depth) (by omega) pc even cache nonzero moves move.1 move.2
    ⟨record.aligned, record.span, record.key, again, record.hash⟩ digest
    (fun t e at_ cached room => ?_) (fun valid => ?_) room).bind
    fun t ⟨back, bit, spent, _⟩ =>
      .done ⟨back, by rw [bit]; split <;> rfl, spent.grown, fun x safe => spent.kept x safe nofun⟩
  · have f := e.frame
    refine (WitnessVerify.kindRun (linkedMore code (fun _ => id) f.same)
      (given.now (fun _ => id) f.same) (f.enter le_rfl (Nat.zero_le _)).rebase cached
      (show V.depth + 80 ≤ 80 + V.depth by omega)
      e.pc e.even (by rw [at_]; exact record.kept fun x h => f.same x h.2) short digest
      room).bind fun w reply => .done ⟨reply.back, reply.bit,
        ⟨reply.grown, fun x safe _ => reply.kept x safe⟩, trivial⟩
  unfold Valid at valid
  rwa [ite_eq_right parses] at valid

/-- CheckSignature, called with a cache that `C` allows and an ECDSA record,
returns the verdict. With a cache memmove is linked, the record names its
signature again as the one for the cache, and the key does not have 32 bytes.
The call has at least `depth` bytes of stack and takes at most `fee` from the
heap. -/
def Checks (p : Permissions) (lib : Library) (H : GoHeap) (V : Service) (depth fee : Nat)
    (C : (Word → Prop) → Memory → Word → Prop) : Prop :=
  ∀ (I : Word → Prop) (s : State) (key der hash : List UInt8) (D : Nat),
    Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature) →
    Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck) →
    EcdsaGiven p lib I H V s.mem → GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem →
    depth ≤ D → writerAssert.Cached p H s.mem → s.pc = btcdRV64CheckSignatureBase →
    s.regs 1 &&& ~~~1 = s.regs 1 → C I s.mem (s.regs 10) →
    EcdsaRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key der hash →
    (s.regs 10 ≠ 0 → MoveCode p I s.mem ∧
      SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 11 + 56) der ∧ key.length ≠ 32) →
    key.length ≤ 520 ∧ der.length < 520 → hash.length = 32 → fee ≤ H.room s.mem →
    Served p lib (Replied H fee (Secp256k1.Ecdsa.verifyEncoded false key der hash) s) s

/-- Without a cache the needs of ecdsaVerify give the contract. -/
theorem checks_nil : Checks p lib H V (V.depth + 104) V.fee fun _ _ sc => sc = 0 :=
  fun _ _ _ _ _ _ check code given frame deep cached pc even none record _ short digest room =>
    WitnessVerify.checkRun check code given frame cached deep pc even none record short digest room

/-- With a cache that finds only checks that pass, the needs of ecdsaVerify,
memmove and the contracts of the cache give the contract, for any such cache
and also without one. -/
theorem checks_held (moves : Moves p lib) :
    Checks p lib H V (240 + dc + V.depth) (feeC + V.fee + feeC) (Held p lib H dc feeC) :=
  fun _ _ _ _ _ _ check code given frame deep cached pc even cache record facts short digest
    room => by
    rcases cache with none | ⟨nonzero, cache⟩
    · exact (WitnessVerify.checkRun check code given frame cached (by omega) pc even none record
        short digest (by omega)).bind fun t reply =>
          .done { reply with grown := ⟨reply.grown.live, by have := reply.grown.room; omega⟩ }
    obtain ⟨move, again, parses⟩ := facts nonzero
    exact ecdsa_run check code given frame cached (by omega) pc even cache nonzero moves move
      record again parses short digest room

end BtcLean.Impl.ISA.RV64.SigCache
