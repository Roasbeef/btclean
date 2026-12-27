import BtcLean.Crypto.Secp256k1.Schnorr
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.SliceArg
import BtcLean.Impl.ISA.X86.EcdsaVerifies

/-!
  # The signature cache of btcd on x86-64

  When the engine has a signature cache, checkSignature calls the method
  checkSignature of the cache. That method copies the signature hash, asks
  Exists whether the cache holds the check, and otherwise runs verifySigCheck
  and on success calls Add. Exists and Add take the cache's lock and use a Go
  map. Their code stays outside the proof, so their behavior is a contract.

  A cache entry is the signature hash with a signature and a public key.
  Exists compares both byte for byte after the lookup by hash. The cache holds
  only checks that pass: an entry with a key of 32 bytes is a BIP340 check of
  the first 64 bytes of its signature, and any other entry is an ECDSA check
  of the whole signature. This is what `Finds` states. Add only adds checks
  that verifySigCheck has just accepted, so the contract for Add asks that the
  check passes, and the real cache keeps this property. Other goroutines share
  the cache, so its memory is not part of the proof. Like the runtime's records
  it may change during the call.

  The contracts are stated for the cache at one address. A nil cache needs
  none.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The check that a cache entry stands for passes: a BIP340 check of the first
64 bytes of the signature for a key of 32 bytes, and an ECDSA check of the whole
signature for any other key. -/
def Valid (hash sig key : List UInt8) : Prop :=
  if key.length = 32 then Secp256k1.Schnorr.verify key hash (sig.take 64) = true
  else Secp256k1.Ecdsa.verifyEncoded false key sig hash = true

/-- The bytes from the return address to the end of the arguments of Exists and
Add: the return address, the hash of 32 bytes on the stack and the spill slots
of the cache and the two slices. -/
abbrev slots : Nat := 96

/-- Exists, entered for the cache `sc`, with the signature hash in the argument
slots and the signature and the key as slices in registers, returns. A nonzero
low byte of its result means that the entry is in the cache, and so its check
passes. The call has `depth` bytes of stack below its return address, takes at
most `fee` from the heap and writes only its argument slots. -/
def Finds (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (sc : Word) : Prop :=
  ∀ (hash sig key : List UInt8) (s : State),
    GoEnter p H depth slots btcdAMD64SigCacheExistsBase btcdAMD64SigCacheExists I start s →
    s.regs 0 = sc → hash.length = 32 → Stored (s.regs 4 + 8) hash s.mem →
    SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) sig →
    SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 6) (s.regs 8) (s.regs 9) key →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ ((t.regs 0).truncate 8 ≠ 0 → Valid hash sig key) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] fee s.mem t.mem) s

/-- Add, entered for the cache `sc` with the same arguments, returns if the
check passes. The call has `depth` bytes of stack below its return address,
takes at most `fee` from the heap and writes only its argument slots. -/
def Adds (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (sc : Word) : Prop :=
  ∀ (hash sig key : List UInt8) (s : State),
    GoEnter p H depth slots btcdAMD64SigCacheAddBase btcdAMD64SigCacheAdd I start s →
    s.regs 0 = sc → hash.length = 32 → Stored (s.regs 4 + 8) hash s.mem →
    SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 3) (s.regs 1) (s.regs 7) sig →
    SliceArg p H ⟨s.regs 4, depth, slots⟩ s.mem (s.regs 6) (s.regs 8) (s.regs 9) key →
    Valid hash sig key → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, slots - 8)] fee s.mem t.mem) s

/-- The cache at `sc` and its two methods: the code is linked, and both methods
meet their contracts. -/
structure Cache (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) (sc : Word) : Prop where
  /-- The code of the method checkSignature. -/
  check : Linked p I start (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck)
  /-- The code of Exists. -/
  existsCode : Linked p I start (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists)
  /-- The code of Add. -/
  addCode : Linked p I start (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd)
  /-- Exists finds only checks that pass. -/
  finds : Finds p lib H depth fee I start sc
  /-- Add returns if it gets a check that passes. -/
  adds : Adds p lib H depth fee I start sc

/-- The signature cache that an engine holds: none, or a cache that finds only
checks that pass. -/
def Held (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (sc : Word) : Prop :=
  sc = 0 ∨ sc ≠ 0 ∧ Cache p lib H depth fee I start sc

end BtcLean.Impl.ISA.X86.SigCache
