import BtcLean.Impl.ISA.RV64.AtomicAdd
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.RV64.GoAsks
import BtcLean.Impl.ISA.RV64.SigCacheSlot
import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheEntry
import BtcLean.Impl.ISA.X86.SigCacheContract

/-!
  # What btcd's signature cache needs from the Go runtime on RV64

  Exists and Add take the lock of the cache and use its Go map. The lock and
  the map are shared by all goroutines that check signatures, and the code of
  the runtime behind them is not part of the proof. This module states what
  the two methods rely on.

  The map belongs to the cache alone, and only Add writes to it. The contract
  for the assignment therefore may ask that the check of the new entry passes,
  and the contract for the lookup may promise that a found entry stands for a
  check that passes. The bytes of an entry's signature and key are ordinary
  heap objects that no code changes. The memory of the lock and of the map is
  shared, so nothing is known about its contents.

  The stated numbers of bytes above the stack pointer are the frame of the
  method that calls and the slots of its arguments. This part of the stack
  holds no entry.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SigCache (Entry)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigCache (Valid)

/-- The linked type of the map from signature hashes to entries. -/
abbrev mapType : Word := 0x4e9ec0

/-- The linked type of an entry. -/
abbrev entryType : Word := 0x51b7c0

/-- The bytes from the stack pointer of Exists to the end of its arguments. -/
abbrev seen : Nat := 240

/-- The same number for Add. -/
abbrev held : Nat := 344

/-- The bytes that a caller at `sp` may rely on: readable, left alone by the
runtime and outside the `n` bytes at `sp`. -/
def Fixed (p : Permissions) (H : GoHeap) (n : Nat) (sp : Word) (m : Memory) (x : Word) : Prop :=
  p.readable x ∧ H.Safe sp m x ∧ n ≤ (x - sp).toNat

/-- The lookup for `hash` returned the address of a value in register 10. If
the low byte of register 11 is not zero, the value is an entry whose check
passes. The bound for the two lengths holds because btcd reads the signature
and the key from transactions. -/
def Found (p : Permissions) (H : GoHeap) (hash : List UInt8) (s t : State) : Prop :=
  (t.regs 10).toNat % 8 = 0 ∧ Span p.readable (t.regs 10) 48 ∧
    (t.regs 11 &&& 0xff ≠ 0 → (∀ i, i < 48 → seen ≤ (t.regs 10 + word i - s.regs 2).toNat) ∧
      ∃ sig key, Entry (Fixed p H seen (s.regs 2) t.mem) t.mem (t.regs 10) sig key ∧
        Valid hash sig key ∧ sig.length < 2 ^ 31 ∧ key.length < 2 ^ 31)

/-- The library serves the lock and the map of the cache at `sc`, whose map is
at `M`. Each function needs `d` bytes of stack and at most `fee` from the
heap. -/
structure CacheTools (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (sc M : Word) :
    Prop where
  /-- Exists adds one to the counter of the readers. -/
  enter : Atomic p lib (btcdRV64SigCacheExistsBase + 78) 31 5 6
  /-- Exists takes one from it at the end. -/
  leave : Atomic p lib (btcdRV64SigCacheExistsBase + 260) 31 6 5
  /-- A reader waits until the writer releases the lock. -/
  wait : Asks p lib H d fee 32 (btcdRV64SemacquireReadBase, btcdRV64SemacquireRead)
    (fun s => s.regs 10 = sc + 12) (Spares p H fee fun sp => [(sp + 8, 24)])
  /-- The last reader wakes a waiting writer. -/
  wake : Asks p lib H d fee 24 (btcdRV64ReadUnlockSlowBase, btcdRV64ReadUnlockSlow)
    (fun s => s.regs 10 = sc) (Spares p H fee fun sp => [(sp + 8, 16)])
  /-- A writer takes the lock. -/
  lock : Asks p lib H d fee 16 (btcdRV64RWMutexLockBase, btcdRV64RWMutexLock)
    (fun s => s.regs 10 = sc) (Spares p H fee fun sp => [(sp + 8, 8)])
  /-- A writer releases the lock. -/
  unlock : Asks p lib H d fee 16 (btcdRV64RWMutexUnlockBase, btcdRV64RWMutexUnlock)
    (fun s => s.regs 10 = sc) (Spares p H fee fun sp => [(sp + 8, 8)])
  /-- Exists looks a signature hash up. -/
  find : ∀ hash : List UInt8, hash.length = 32 →
    Asks p lib H d fee seen (btcdRV64MapAccess2Base, btcdRV64MapAccess2)
      (fun s => s.regs 10 = mapType ∧ s.regs 11 = M ∧ s.regs 12 = s.regs 2 + 152 ∧
        Stored (s.regs 2 + 152) hash s.mem)
      fun s t => Spares p H fee (fun sp => [(sp + 8, 24)]) s t ∧ Found p H hash s t
  /-- Add starts an iteration over a full map to find an old key. The iterator
  is in the frame of Add, and its first word is the address of a key or
  nil. -/
  next : Asks p lib H d fee held (btcdRV64MapIterStartBase, btcdRV64MapIterStart)
    (fun s => s.regs 10 = mapType ∧ s.regs 11 = M ∧ s.regs 12 = s.regs 2 + 120)
    fun s t => Spares p H fee (fun sp => [(sp + 120, 96), (sp + 8, 24)]) s t ∧
      (readLE t.mem (s.regs 2 + 120) 8 ≠ 0 →
        Span p.readable (readLE t.mem (s.regs 2 + 120) 8) 32 ∧ ∀ i, i < 32 →
          held ≤ (readLE t.mem (s.regs 2 + 120) 8 + word i - s.regs 2).toNat)
  /-- Add deletes that key, which it copied to its frame. -/
  delete : Asks p lib H d fee held (btcdRV64MapDeleteBase, btcdRV64MapDelete)
    (fun s => s.regs 10 = mapType ∧ s.regs 11 = M ∧ s.regs 12 = s.regs 2 + 39)
    (Spares p H fee fun sp => [(sp + 8, 24)])
  /-- Add gets the place for a new entry. The entry is ready in the frame of
  Add, and its check passes. Add copies it to that place. -/
  assign : ∀ hash sig key : List UInt8, hash.length = 32 → Valid hash sig key →
    Asks p lib H d fee held (btcdRV64MapAssignBase, btcdRV64MapAssign)
      (fun s => s.regs 10 = mapType ∧ s.regs 11 = M ∧ s.regs 12 = s.regs 2 + 256 ∧
        Stored (s.regs 2 + 256) hash s.mem ∧
        Entry (Fixed p H held (s.regs 2) s.mem) s.mem (s.regs 2 + 72) sig key)
      fun s t => Spares p H fee (fun sp => [(sp + 8, 24)]) s t ∧ Slot p H (t.regs 10)
  /-- During a garbage collection Add tells the collector about the pointers
  that it is about to overwrite and to store. -/
  barrier : Asks p lib H d fee held (btcdRV64BarrierMoveBase, btcdRV64BarrierMove)
    (fun s => s.regs 10 = entryType ∧ Slot p H (s.regs 11) ∧ s.regs 12 = s.regs 2 + 72)
    (Spares p H fee fun sp => [(sp + 8, 24)])

end BtcLean.Impl.ISA.RV64.SigCache
