import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.HeapRegrant
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.HeapService
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.SysVEntry

/-!
  # The storage contract of x86-64 Core

  The code of the C library and of the C++ allocator stays outside the
  proof. This contract gives the caller's duties and the effect of each
  function for any allocator state. A function may change its own bytes,
  its result and 4 KiB below the return link.

  Requests are bounded by 56 KiB. That is a script stack with room for 2304
  headers, more than EvalScript reaches when a full stack grows.
  The signature helper's largest request is half as much again as a script of
  10,000 bytes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- A byte that ordinary user code can read and write. -/
def Data (p : Permissions) (x : Word) : Prop :=
  x.toNat < 2 ^ 47 ∧ p.readable x ∧ p.writable x

/-- The size of the largest request that counts as one, and of the largest
result of `realloc`. -/
def heapLimit : Nat := 57344

/-- The stack that a storage function may use. -/
def heapScratch (s : State) : List (Word × Nat) := [(s.regs 4 - 4096, 4096)]

variable {p : Permissions}

/-- The further conditions of each function. RDI is the first argument,
RSI the second and RDX the third. -/
def HeapService.needs (H : Heap (Data p)) (s : State) : HeapService → Prop
  | .malloc | .new => 0 < (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ largeLimit ∧
      ∃ k, H.room s.mem (k + units (s.regs 7).toNat)
  | .realloc => 0 < (s.regs 6).toNat ∧ (s.regs 6).toNat ≤ heapLimit ∧
      (∃ k, H.room s.mem (k + 1)) ∧ ∃ n, H.block s.mem (s.regs 7) n
  | .free => ∃ n, H.block s.mem (s.regs 7) n
  | .delete => H.block s.mem (s.regs 7) (s.regs 6).toNat
  | .move => UserSpan p.readable (s.regs 6) (s.regs 2).toNat ∧
      UserSpan p.writable (s.regs 7) (s.regs 2).toNat ∧
      DisjointRead (s.regs 4 - 4096) 4104 (s.regs 6) (s.regs 2).toNat ∧
      DisjointRead (s.regs 4 - 4096) 4104 (s.regs 7) (s.regs 2).toNat

/-- What each function does. RAX holds the address of a new block, or the
destination of a copy. -/
def HeapService.effect (H : Heap (Data p)) (s t : State) : HeapService → Prop
  | .malloc | .new => H.Grant (heapScratch s) s.mem t.mem (s.regs 7).toNat (t.regs 0)
  | .realloc => ∀ n, H.block s.mem (s.regs 7) n →
      H.Regrant (heapScratch s) s.mem t.mem (s.regs 7) n (s.regs 6).toNat (t.regs 0)
  | .free => ∀ n, H.block s.mem (s.regs 7) n →
      H.Release (heapScratch s) s.mem t.mem (s.regs 7) n
  | .delete => H.Release (heapScratch s) s.mem t.mem (s.regs 7) (s.regs 6).toNat
  | .move => Changes ((s.regs 7, (s.regs 2).toNat) :: heapScratch s) s.mem t.mem ∧
      (∀ i < (s.regs 2).toNat, t.mem (s.regs 7 + word i) = s.mem (s.regs 6 + word i)) ∧
      t.regs 0 = s.regs 7

/-- The contract for the six functions, selected by the program counter. -/
def heapLibrary (H : Heap (Data p)) : Library where
  ready s := ∃ k : HeapService, s.pc = k.base ∧ SysVEntry p 4096 s ∧ k.needs H s
  reply s t := Back s t ∧ ∀ k : HeapService, s.pc = k.base → k.effect H s t

end BtcLean.Impl.ISA.X86
