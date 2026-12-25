import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.X86.CText
import BtcLean.Impl.ISA.X86.HeapLibrary
import BtcLean.Impl.ISA.X86.NumberError
import BtcLean.Impl.ISA.X86.Raised
import BtcLean.Impl.ISA.X86.ThrowService
import BtcLean.Impl.ISA.X86.ThrowTables
import BtcLean.Impl.ISA.X86.Unwinding

/-!
  # The contract of the C++ exception runtime for x86-64 Core

  This contract is an assumption of its own. The theorems about EvalScript
  that need it name it, and the theorems without it exclude script numbers
  that are too long.

  The contract covers seven functions: strlen, memcpy, the constructor of
  `std::runtime_error`, and four functions of the exception runtime. For
  `__cxa_throw` it says that control continues where the exception tables of
  the binary say, with the registers that the frame records give. `unwind`
  computes both from the bytes of the tables, which must be in memory. The
  other functions return to their caller.

  A function may change its own records, its results and the stack below the
  return link: 16 KiB for `__cxa_throw` and 4 KiB for the others. Each
  object that the runtime takes from the program's storage uses up one
  request, as with malloc.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- The functions through which an exception passes. -/
def throwTables : List Unwind.Entry := [numberTables, evalTables]

/-- The exception tables are in memory. -/
def TablesLoaded (p : Permissions) (m : Memory) : Prop :=
  ∀ e ∈ throwTables, ∀ i ∈ e.images, Mapped (BitVec.ofNat 64 i.1) i.2 m ∧
    UserSpan p.readable (BitVec.ofNat 64 i.1) i.2.size

/-- The place where the exception of a call of `__cxa_throw` is caught, and
the registers there. -/
def caughtAt (s : State) : Option (Word × (Nat → Word)) :=
  unwind throwTables s.mem 64 (readLE s.mem (s.regs 4) 8)
    fun j => if j = 4 then s.regs 4 + 8#64 else s.regs j

/-- The stack that a function may use. -/
def throwScratch (k : ThrowService) (s : State) : List (Word × Nat) :=
  [(s.regs 4 - BitVec.ofNat 64 k.depth, k.depth)]

/-- The stack that a function may use, with its return link, does not reach
the range. -/
def Beyond (k : ThrowService) (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 4 - BitVec.ofNat 64 k.depth) (k.depth + 8) a n

variable {p : Permissions}

/-- What a caller of each function must establish. RDI is the first
argument, RSI the second and RDX the third. -/
def ThrowService.needs (H : Heap (Data p)) (F : Flight H) (s : State) : ThrowService → Prop
  | .length => ∃ text, CText p s.mem (s.regs 7) text ∧
      Beyond .length s (s.regs 7) (text.length + 1)
  | .copy => UserSpan p.readable (s.regs 6) (s.regs 2).toNat ∧
      UserSpan p.writable (s.regs 7) (s.regs 2).toNat ∧
      DisjointRead (s.regs 7) (s.regs 2).toNat (s.regs 6) (s.regs 2).toNat ∧
      Beyond .copy s (s.regs 6) (s.regs 2).toNat ∧ Beyond .copy s (s.regs 7) (s.regs 2).toNat
  | .allocate => s.regs 7 = 16#64 ∧ ∃ k, H.room s.mem (k + 1)
  | .describe => H.Owned s.mem (s.regs 7) 16 ∧ UserSpan p.writable (s.regs 7) 16 ∧
      Beyond .describe s (s.regs 7) 16 ∧
      UserSpan p.readable (s.regs 6) 16 ∧ Beyond .describe s (s.regs 6) 16 ∧
      DisjointRead (s.regs 7) 16 (s.regs 6) 16 ∧
      (∃ n ≤ 1024, readLE s.mem (s.regs 6 + 8#64) 8 = word n ∧
        UserSpan p.readable (readLE s.mem (s.regs 6) 8) n ∧
        Beyond .describe s (readLE s.mem (s.regs 6) 8) n ∧
        DisjointRead (s.regs 7) 16 (readLE s.mem (s.regs 6) 8) n) ∧
      ∃ k, H.room s.mem (k + 1)
  | .raise => (∃ rep n, NumberError H s.mem (s.regs 7) rep n) ∧
      s.regs 6 = coreAMD64NumberErrorType ∧ s.regs 2 = coreAMD64NumberErrorEnd ∧
      TablesLoaded p s.mem ∧
      ∃ pad g, caughtAt s = some (pad, g) ∧
        UserSpan p.readable (s.regs 4) (g 4 - s.regs 4).toNat
  | .begin => F.raised s.mem (s.regs 7)
  | .finish => F.caught s.mem

/-- What each function does. -/
def ThrowService.effect (H : Heap (Data p)) (F : Flight H) (s t : State) : ThrowService → Prop
  | .length => Back s t ∧ Changes (throwScratch .length s) s.mem t.mem ∧
      ∀ text, CText p s.mem (s.regs 7) text → t.regs 0 = word text.length
  | .copy => Back s t ∧
      Changes ((s.regs 7, (s.regs 2).toNat) :: throwScratch .copy s) s.mem t.mem ∧
      ∀ i < (s.regs 2).toNat, t.mem (s.regs 7 + word i) = s.mem (s.regs 6 + word i)
  | .allocate => Back s t ∧ H.Grant (throwScratch .allocate s) s.mem t.mem 16 (t.regs 0)
  | .describe => Back s t ∧ ∀ n ≤ 1024, readLE s.mem (s.regs 6 + 8#64) 8 = word n → ∃ rep,
      H.Grant ((s.regs 7, 16) :: throwScratch .describe s) s.mem t.mem (n + 25) rep ∧
        ErrorText H t.mem (s.regs 7) rep n
  | .raise => ∀ pad g rep n, caughtAt s = some (pad, g) →
      NumberError H s.mem (s.regs 7) rep n → Raised F s t pad g ∧
      ∃ mid, H.Release (throwScratch .raise s) s.mem mid rep (n + 25) ∧
        H.Release (throwScratch .raise s) mid t.mem (s.regs 7) 16
  | .begin => Back s t ∧ H.Quiet (throwScratch .begin s) s.mem t.mem ∧ F.caught t.mem
  | .finish => Back s t ∧ H.Quiet (throwScratch .finish s) s.mem t.mem

/-- The contract for the seven functions, selected by the program counter. -/
def throwLibrary (H : Heap (Data p)) (F : Flight H) : Library where
  ready s := ∃ k : ThrowService, s.pc = k.base ∧ SysVEntry p k.depth s ∧ k.needs H F s
  reply s t := ∀ k : ThrowService, s.pc = k.base → k.effect H F s t

end BtcLean.Impl.ISA.X86
