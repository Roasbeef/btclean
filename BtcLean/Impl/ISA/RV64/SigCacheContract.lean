import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SigCacheImages
import BtcLean.Impl.ISA.SliceArg
import BtcLean.Impl.ISA.X86.SigCacheContract

/-!
  # The signature cache of btcd on RV64

  When the engine has a signature cache, checkSignature calls the method
  checkSignature of the cache. That method copies the signature hash, asks
  Exists whether the cache holds the check, and otherwise runs verifySigCheck
  and on success calls Add. This module states what checkSignature needs from
  Exists and Add. Both methods meet these contracts, see `SigCacheMade`.

  The contracts say the same as those for x86-64, and `Valid` is shared. A hit
  of the cache stands for a check that passes. Other goroutines share the
  cache, so its memory is not part of the proof.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.SigCache (Valid)

/-- The bytes from the saved link of the caller to the end of the arguments of
Exists and Add: the link, the hash of 32 bytes on the stack and the spill slots
of the cache and the two slices. -/
abbrev slots : Nat := 96

/-- Exists, entered for the cache `sc`, with the signature hash in the argument
slots and the signature and the key as slices in registers, returns. A nonzero
low byte of its result means that the entry is in the cache, and so its check
passes. The call has `depth` bytes of stack, takes at most `fee` from the heap
and writes only its argument slots. -/
def Finds (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (sc : Word) : Prop :=
  ∀ (hash sig key : List UInt8) (s : State),
    GoEnter p H depth slots btcdRV64SigCacheExistsBase btcdRV64SigCacheExists I start s →
    s.regs 10 = sc → hash.length = 32 → Stored (s.regs 2 + 8) hash s.mem →
    SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) sig →
    SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 14) (s.regs 15) (s.regs 16) key →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ (t.regs 10 &&& 0xff ≠ 0 → Valid hash sig key) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] fee s.mem t.mem) s

/-- Add, entered for the cache `sc` with the same arguments, returns if the
check passes. The call has `depth` bytes of stack, takes at most `fee` from the
heap and writes only its argument slots. -/
def Adds (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (sc : Word) : Prop :=
  ∀ (hash sig key : List UInt8) (s : State),
    GoEnter p H depth slots btcdRV64SigCacheAddBase btcdRV64SigCacheAdd I start s →
    s.regs 10 = sc → hash.length = 32 → Stored (s.regs 2 + 8) hash s.mem →
    SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) sig →
    SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 14) (s.regs 15) (s.regs 16) key →
    Valid hash sig key → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] fee s.mem t.mem) s

/-- The cache at `sc` and its two methods: the code is linked, and both methods
meet their contracts. -/
structure Cache (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat)
    (I : Word → Prop) (start : Memory) (sc : Word) : Prop where
  /-- The code of the method checkSignature. -/
  check : Linked p I start (btcdRV64SigCacheCheckBase, btcdRV64SigCacheCheck)
  /-- The code of Exists. -/
  existsCode : Linked p I start (btcdRV64SigCacheExistsBase, btcdRV64SigCacheExists)
  /-- The code of Add. -/
  addCode : Linked p I start (btcdRV64SigCacheAddBase, btcdRV64SigCacheAdd)
  /-- Exists finds only checks that pass. -/
  finds : Finds p lib H depth fee I start sc
  /-- Add returns if it gets a check that passes. -/
  adds : Adds p lib H depth fee I start sc

/-- The signature cache that an engine holds: none, or a cache that finds only
checks that pass. -/
def Held (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (sc : Word) : Prop :=
  sc = 0 ∨ sc ≠ 0 ∧ Cache p lib H depth fee I start sc

end BtcLean.Impl.ISA.RV64.SigCache
