import BtcLean.Impl.ISA.RV64.SigCacheChecks
import BtcLean.Impl.ISA.RV64.SigCacheDispatch
import BtcLean.Impl.ISA.RV64.SigCacheTapChecks

/-!
  # btcd's CheckSignature with a signature cache on RV64

  An engine may hold no signature cache, or one whose two methods meet their
  contracts. In both cases CheckSignature returns the verdict of the check. A
  hit of the cache stands for a check that passed, and after a miss the
  verifier runs.

  Checked claims:
  * CheckSignature returns the ECDSA verdict and the BIP340 verdict with any
    such cache.
  * It needs 136 bytes of stack more than the cache and the verifier, and two
    fees of the cache.
  * Hence a caller of the Taproot verifiers may hold any such cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Taproot (Judged)
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaCode EcdsaRecord Replied linkedMore)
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

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service}
  {D dc e most fee feeC : Nat} {I : Word → Prop} {s : State}
  {key der sig whole hash : List UInt8}

/-- Every run of CheckSignature with a cache that finds only checks that pass
returns the verdict of an ECDSA check. The record names the signature again as
the one for the cache, and the key does not have 32 bytes. -/
theorem ecdsa_run
    (check : Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature))
    (code : Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (verifies : Ecdsa.Verifies p lib H V) (given : EcdsaCode p I V s.mem)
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
    (fun t e at_ _ room => ?_) (fun valid => ?_) room).bind
    fun t ⟨back, bit, spent, _⟩ =>
      .done ⟨back, by rw [bit]; split <;> rfl, spent.grown, fun x safe => spent.kept x safe nofun⟩
  · have f := e.frame
    refine (WitnessVerify.kindRun (linkedMore code (fun _ => id) f.same)
      verifies (given.now (fun _ => id) f.same) (f.enter le_rfl (Nat.zero_le _)).rebase
      (show V.depth + 80 ≤ 80 + V.depth by omega)
      e.pc e.even (by rw [at_]; exact record.kept fun x h => f.same x h.2) short digest
      room).bind fun w reply => .done ⟨reply.back, reply.bit,
        ⟨reply.grown, fun x safe _ => reply.kept x safe⟩, trivial⟩
  unfold Valid at valid
  rwa [ite_eq_right parses] at valid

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

/-- The needs of a check with a signature cache whose methods need `dc` bytes of
stack and take at most `feeC` from the heap. -/
def service (p : Permissions) (lib : Library) (H : GoHeap) (dc feeC : Nat) (V : Service) :
    Service :=
  { V with
    depth := 136 + dc + V.depth
    fee := feeC + V.fee + feeC
    allows := Held p lib H dc feeC
    bare := fun _ _ => .inl rfl }

/-- The contracts of ecdsaVerify, of memmove and of the cache give the contract
of CheckSignature, for any cache that finds only checks that pass and also
without one. A heap with room for the check has valid caches of type
assertions. -/
theorem checks_held (moves : Moves p lib) (verifies : Ecdsa.Verifies p lib H V)
    (cached : ∀ m, feeC + V.fee + feeC ≤ H.room m → writerAssert.Cached p H m) :
    Checks p lib H (service p lib H dc feeC V) :=
  fun _ s _ _ _ _ check code given frame deep pc even cache record again parses short digest
    room => by
    have code' : EcdsaCode p _ V s.mem := ⟨given.code, given.image, given.barrier⟩
    dsimp only [service] at deep room
    rcases cache.here with none | ⟨nonzero, held⟩
    · exact (WitnessVerify.checkRun check code verifies code' frame (by omega) pc even none
        record short digest (by omega)).bind fun t reply =>
          .done { reply with grown := ⟨reply.grown.live, by
            have := reply.grown.room
            dsimp only [service]
            omega⟩ }
    exact ecdsa_run check code verifies code' frame (cached _ room) (by omega) pc even held
      nonzero moves (cache.move nonzero) record again parses short digest room

/-- The Schnorr calls, the contract of memmove and those of the cache give the
contract for a BIP340 check, for any cache that finds only checks that pass and
also without one. -/
theorem tapChecks_held (moves : Moves p lib) (calls : SchnorrCalls p lib H e most fee) :
    TapChecks p lib H (136 + dc + e) most (feeC + fee + feeC) (Held p lib H dc feeC) :=
  fun _ _ _ _ _ _ check code verify frame deep cached pc even cache record facts short digest full
    room => by
    rcases cache.here with none | ⟨nonzero, held⟩
    · exact (Taproot.checkRun check code verify calls frame cached (by omega) pc even none record
        short digest full (by omega)).bind fun t ⟨back, bit, effect⟩ =>
          .done ⟨back, bit, effect.weaken (by omega)⟩
    obtain ⟨whole, forCache, xonly, part⟩ := facts nonzero
    exact schnorr_run check code verify calls frame cached (by omega) pc even held nonzero moves
      (cache.move nonzero) record forCache xonly part short digest full room

/-- A caller of the Taproot verifiers may hold any cache that finds only checks
that pass, and it may hold none. -/
theorem TapCache.held {start : Memory} {sc : Word} (moves : Moves p lib)
    (calls : SchnorrCalls p lib H e most fee)
    (cache : Allowed p (Held p lib H dc feeC) I start sc) :
    TapCache p lib H (136 + dc + e) most (feeC + fee + feeC) I start sc :=
  ⟨_, tapChecks_held moves calls, cache⟩

end BtcLean.Impl.ISA.RV64.SigCache
