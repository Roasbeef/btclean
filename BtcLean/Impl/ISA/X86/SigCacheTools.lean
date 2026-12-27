import BtcLean.Impl.ISA.SigCacheCallImages
import BtcLean.Impl.ISA.SigCacheEntry
import BtcLean.Impl.ISA.X86.GoAsk
import BtcLean.Impl.ISA.X86.SigCacheContract
import BtcLean.Impl.ISA.X86.SigCacheSlot

/-!
  # What btcd's signature cache needs from the Go runtime on x86-64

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

  A function of the runtime is entered with the return address at its stack
  pointer. The stated numbers of bytes from there are the return address, the
  frame of the method that calls and the slots of its arguments. This part of
  the stack holds no entry.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SigCache (Entry)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked type of the map from signature hashes to entries. -/
abbrev mapType : Word := 0xa00860

/-- The linked type of an entry. -/
abbrev entryType : Word := 0xa31e00

/-- The bytes from the stack pointer of Exists to the end of its arguments. -/
abbrev seen : Nat := 232

/-- The same number for Add. -/
abbrev held : Nat := 344

/-- The bytes that a routine with its frame at `sp` may rely on: readable, left
alone by the runtime and outside the `n` bytes at `sp`. -/
def Fixed (p : Permissions) (H : GoHeap) (n : Nat) (sp : Word) (m : Memory) (x : Word) : Prop :=
  p.readable x ∧ H.Safe sp m x ∧ n ≤ (x - sp).toNat

/-- The lookup for `hash`, entered at `s`, returned the address of a value in
RAX. The value lies in the heap or in the zero value of the runtime, so outside
the frame of Exists. If the low byte of RBX is not zero, the value is an entry
whose check passes. The bound for the two lengths holds because btcd reads the
signature and the key from transactions. -/
def Found (p : Permissions) (H : GoHeap) (hash : List UInt8) (s t : State) : Prop :=
  Span p.readable (t.regs 0) 48 ∧
    (∀ i, i < 48 → seen ≤ (t.regs 0 + word i - (s.regs 4 + 8)).toNat) ∧
    ((t.regs 3).truncate 8 ≠ 0 →
      ∃ sig key, Entry (Fixed p H seen (s.regs 4 + 8) t.mem) t.mem (t.regs 0) sig key ∧
        Valid hash sig key ∧ sig.length < 2 ^ 31 ∧ key.length < 2 ^ 31)

/-- The library serves the lock and the map of the cache at `sc`, whose map is
at `M`. Each function needs `d` bytes of stack and at most `fee` from the
heap. -/
structure CacheTools (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (sc M : Word) :
    Prop where
  /-- Exists adds one to the counter of the readers. -/
  enter : Atomic p lib (btcdAMD64SigCacheExistsBase + 69)
  /-- Exists takes one from it at the end. -/
  leave : Atomic p lib (btcdAMD64SigCacheExistsBase + 224)
  /-- A reader waits until the writer releases the lock. -/
  wait : Asks p lib H d fee 32 (btcdAMD64SemacquireReadBase, btcdAMD64SemacquireRead)
    (fun s => s.regs 0 = sc + 12) (Spares p H fee fun sp => [(sp + 8, 24)])
  /-- The last reader wakes a waiting writer. -/
  wake : Asks p lib H d fee 24 (btcdAMD64ReadUnlockSlowBase, btcdAMD64ReadUnlockSlow)
    (fun s => s.regs 0 = sc) (Spares p H fee fun sp => [(sp + 8, 16)])
  /-- A writer takes the lock. -/
  lock : Asks p lib H d fee 16 (btcdAMD64RWMutexLockBase, btcdAMD64RWMutexLock)
    (fun s => s.regs 0 = sc) (Spares p H fee fun sp => [(sp + 8, 8)])
  /-- A writer releases the lock. -/
  unlock : Asks p lib H d fee 16 (btcdAMD64RWMutexUnlockBase, btcdAMD64RWMutexUnlock)
    (fun s => s.regs 0 = sc) (Spares p H fee fun sp => [(sp + 8, 8)])
  /-- Exists looks a signature hash up. -/
  find : ∀ hash : List UInt8, hash.length = 32 →
    Asks p lib H d fee (8 + seen) (btcdAMD64MapAccess2Base, btcdAMD64MapAccess2)
      (fun s => s.regs 0 = mapType ∧ s.regs 3 = M ∧ s.regs 1 = s.regs 4 + 152 ∧
        Stored (s.regs 4 + 152) hash s.mem)
      fun s t => Spares p H fee (fun sp => [(sp + 8, 24)]) s t ∧ Found p H hash s t
  /-- Add starts an iteration over a full map to find an old key. The iterator
  is in the frame of Add, and its first word is the address of a key or
  nil. -/
  next : Asks p lib H d fee (8 + held) (btcdAMD64MapIterStartBase, btcdAMD64MapIterStart)
    (fun s => s.regs 0 = mapType ∧ s.regs 3 = M ∧ s.regs 1 = s.regs 4 + 120)
    fun s t => Spares p H fee (fun sp => [(sp + 120, 96), (sp + 8, 24)]) s t ∧
      (readLE t.mem (s.regs 4 + 120) 8 ≠ 0 →
        Span p.readable (readLE t.mem (s.regs 4 + 120) 8) 32 ∧ ∀ i, i < 32 →
          held ≤ (readLE t.mem (s.regs 4 + 120) 8 + word i - (s.regs 4 + 8)).toNat)
  /-- Add deletes that key, which it copied to its frame. -/
  delete : Asks p lib H d fee (8 + held) (btcdAMD64MapDeleteBase, btcdAMD64MapDelete)
    (fun s => s.regs 0 = mapType ∧ s.regs 3 = M ∧ s.regs 1 = s.regs 4 + 39)
    (Spares p H fee fun sp => [(sp + 8, 24)])
  /-- Add gets the place for a new entry. The entry is ready in the frame of
  Add, and its check passes. Add copies it to that place. -/
  assign : ∀ hash sig key : List UInt8, hash.length = 32 → Valid hash sig key →
    Asks p lib H d fee (8 + held) (btcdAMD64MapAssignBase, btcdAMD64MapAssign)
      (fun s => s.regs 0 = mapType ∧ s.regs 3 = M ∧ s.regs 1 = s.regs 4 + 264 ∧
        Stored (s.regs 4 + 264) hash s.mem ∧
        Entry (Fixed p H held (s.regs 4 + 8) s.mem) s.mem (s.regs 4 + 72) sig key)
      fun s t => Spares p H fee (fun sp => [(sp + 8, 24)]) s t ∧ Slot p H (t.regs 0)
  /-- During a garbage collection Add tells the collector about the pointers
  that it is about to overwrite and to store. -/
  barrier : Asks p lib H d fee (8 + held) (btcdAMD64BarrierMoveBase, btcdAMD64BarrierMove)
    (fun s => s.regs 0 = entryType ∧ Slot p H (s.regs 3) ∧ s.regs 1 = s.regs 4 + 72)
    (Spares p H fee fun sp => [(sp + 8, 24)])

end BtcLean.Impl.ISA.X86.SigCache
