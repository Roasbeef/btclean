import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.HeapRelease
import BtcLean.Impl.ISA.RV64.CoreHeapEntry
import BtcLean.Impl.ISA.RV64.CoreHeapService
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The storage contract of RV64 Core

  The code of the C library and of the C++ allocator stays outside the
  proof. This contract gives the caller's duties and the effect of each
  function for any allocator state. A function may change its own bytes,
  its result and 4 KiB below the stack pointer.

  Requests are bounded by 56 KiB. That is a script stack with room for 2304
  headers, more than EvalScript reaches when a full stack grows. The
  signature helper's largest request is half as much again as a script of
  10,000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)

/-- A byte that ordinary user code can read and write. -/
def Data (p : Permissions) (x : Word) : Prop := p.readable x ∧ p.writable x

/-- The size of the largest request that counts as one, and of the largest
result of `realloc`. -/
def heapLimit : Nat := 57344

/-- The stack that a storage function may use. -/
def heapScratch (s : State) : List (Word × Nat) := [(s.regs 2 - 4096, 4096)]

variable {p : Permissions}

/-- The source and the destination of a copy can be used and are not on the
stack of the function. A0 is the destination, A1 the source and A2 the size. -/
def Copying (p : Permissions) (s : State) : Prop :=
  Span p.readable (s.regs 11) (s.regs 12).toNat ∧ Span p.writable (s.regs 10) (s.regs 12).toNat ∧
    DisjointRead (s.regs 2 - 4096) 4096 (s.regs 11) (s.regs 12).toNat ∧
    DisjointRead (s.regs 2 - 4096) 4096 (s.regs 10) (s.regs 12).toNat

/-- The bytes have arrived and A0 is the destination. -/
def Copied (s t : State) : Prop :=
  Changes ((s.regs 10, (s.regs 12).toNat) :: heapScratch s) s.mem t.mem ∧
    (∀ i < (s.regs 12).toNat, t.mem (s.regs 10 + word i) = s.mem (s.regs 11 + word i)) ∧
    t.regs 10 = s.regs 10

/-- The further conditions of each function. A0 is the first argument, A1
the second and A2 the third. -/
def HeapService.needs (H : Heap (Data p)) (s : State) : HeapService → Prop
  | .malloc | .new => 0 < (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ largeLimit ∧
      ∃ k, H.room s.mem (k + units (s.regs 10).toNat)
  | .realloc => 0 < (s.regs 11).toNat ∧ (s.regs 11).toNat ≤ heapLimit ∧
      (∃ k, H.room s.mem (k + 1)) ∧ ∃ n, H.block s.mem (s.regs 10) n
  | .free => ∃ n, H.block s.mem (s.regs 10) n
  | .delete => H.block s.mem (s.regs 10) (s.regs 11).toNat
  | .move => Copying p s
  | .copy => Copying p s ∧
      DisjointRead (s.regs 10) (s.regs 12).toNat (s.regs 11) (s.regs 12).toNat

/-- What each function does. A0 holds the address of a new block, or the
destination of a copy. -/
def HeapService.effect (H : Heap (Data p)) (s t : State) : HeapService → Prop
  | .malloc | .new => H.Grant (heapScratch s) s.mem t.mem (s.regs 10).toNat (t.regs 10)
  | .realloc => ∀ n, H.block s.mem (s.regs 10) n →
      H.Regrant (heapScratch s) s.mem t.mem (s.regs 10) n (s.regs 11).toNat (t.regs 10)
  | .free => ∀ n, H.block s.mem (s.regs 10) n →
      H.Release (heapScratch s) s.mem t.mem (s.regs 10) n
  | .delete => H.Release (heapScratch s) s.mem t.mem (s.regs 10) (s.regs 11).toNat
  | .move | .copy => Copied s t

/-- The contract for the seven functions, selected by the program counter. -/
def heapLibrary (H : Heap (Data p)) : Library where
  ready s := ∃ k : HeapService, s.pc = k.base ∧ AbiEntry p 4096 s ∧ k.needs H s
  reply s t := Back s t ∧ ∀ k : HeapService, s.pc = k.base → k.effect H s t

end BtcLean.Impl.ISA.RV64.CoreSpend
