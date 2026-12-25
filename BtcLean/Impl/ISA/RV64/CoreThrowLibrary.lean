import BtcLean.Impl.ISA.HeapQuiet
import BtcLean.Impl.ISA.RV64.CoreCText
import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.RV64.CoreNumberError
import BtcLean.Impl.ISA.RV64.CoreRaised
import BtcLean.Impl.ISA.RV64.CoreThrowService
import BtcLean.Impl.ISA.RV64.CoreThrowTables
import BtcLean.Impl.ISA.RV64.CoreUnwinding

/-!
  # The contract of the C++ exception runtime for RV64 Core

  This contract is an assumption of its own. The theorems about EvalScript
  that need it name it, and the theorems without it exclude script numbers
  that are too long.

  The contract covers six functions: strlen, the constructor of
  `std::runtime_error`, and four functions of the exception runtime. For
  `__cxa_throw` it says that control continues where the exception tables of
  the binary say, with the registers that the frame records give. `unwind`
  computes both from the bytes of the tables, which must be in memory. The
  other functions return to their caller.

  A function may change its own records, its results and the stack below its
  caller: 16 KiB for `__cxa_throw` and 4 KiB for the others. Each object that
  the runtime takes from the program's storage uses up one request, as with
  malloc.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Back)
open X86 (ErrorText)

/-- The functions through which an exception passes. -/
def throwTables : List Unwind.Entry := [CoreEval.numberTables, CoreEval.evalTables]

/-- The exception tables are in memory. -/
def TablesLoaded (p : Permissions) (m : Memory) : Prop :=
  ∀ e ∈ throwTables, ∀ i ∈ e.images, Mapped (BitVec.ofNat 64 i.1) i.2 m ∧
    Span p.readable (BitVec.ofNat 64 i.1) i.2.size

/-- The place where the exception of a call of `__cxa_throw` is caught, and
the registers there. -/
def caughtAt (s : State) : Option (Word × (Nat → Word)) :=
  unwind throwTables s.mem 64 (s.regs 1) s.regs

/-- The stack that a function may use. -/
def throwScratch (k : ThrowService) (s : State) : List (Word × Nat) :=
  [(s.regs 2 - BitVec.ofNat 64 k.depth, k.depth)]

/-- The stack that a function may use does not reach the range. -/
def Beyond (k : ThrowService) (s : State) (a : Word) (n : Nat) : Prop :=
  DisjointRead (s.regs 2 - BitVec.ofNat 64 k.depth) k.depth a n

variable {p : Permissions}

/-- What a caller of each function must establish. X10 is the first
argument, X11 the second and X12 the third. -/
def ThrowService.needs (H : Heap (Data p)) (F : Flight H) (s : State) : ThrowService → Prop
  | .length => ∃ text, CText p s.mem (s.regs 10) text ∧
      Beyond .length s (s.regs 10) (text.length + 1)
  | .allocate => s.regs 10 = 16#64 ∧ ∃ k, H.room s.mem (k + 1)
  | .describe => (s.regs 10).toNat % 16 = 0 ∧ H.Owned s.mem (s.regs 10) 16 ∧
      Span p.writable (s.regs 10) 16 ∧ Beyond .describe s (s.regs 10) 16 ∧
      (s.regs 11).toNat % 8 = 0 ∧ Span p.readable (s.regs 11) 16 ∧
      Beyond .describe s (s.regs 11) 16 ∧ DisjointRead (s.regs 10) 16 (s.regs 11) 16 ∧
      (∃ n ≤ 1024, readLE s.mem (s.regs 11 + 8#64) 8 = word n ∧
        Span p.readable (readLE s.mem (s.regs 11) 8) n ∧
        Beyond .describe s (readLE s.mem (s.regs 11) 8) n ∧
        DisjointRead (s.regs 10) 16 (readLE s.mem (s.regs 11) 8) n) ∧
      ∃ k, H.room s.mem (k + 1)
  | .raise => (∃ rep n, NumberError H s.mem (s.regs 10) rep n) ∧
      s.regs 11 = coreRV64NumberErrorType ∧ s.regs 12 = coreRV64NumberErrorEnd ∧
      TablesLoaded p s.mem ∧
      ∃ pad g, caughtAt s = some (pad, g) ∧
        Span p.readable (s.regs 2) (g 2 - s.regs 2).toNat
  | .begin => F.raised s.mem (s.regs 10)
  | .finish => F.caught s.mem

/-- What each function does. -/
def ThrowService.effect (H : Heap (Data p)) (F : Flight H) (s t : State) : ThrowService → Prop
  | .length => Back s t ∧ Changes (throwScratch .length s) s.mem t.mem ∧
      ∀ text, CText p s.mem (s.regs 10) text → t.regs 10 = word text.length
  | .allocate => Back s t ∧ H.Grant (throwScratch .allocate s) s.mem t.mem 16 (t.regs 10)
  | .describe => Back s t ∧ ∀ n ≤ 1024, readLE s.mem (s.regs 11 + 8#64) 8 = word n → ∃ rep,
      H.Grant ((s.regs 10, 16) :: throwScratch .describe s) s.mem t.mem (n + 25) rep ∧
        ErrorText H t.mem (s.regs 10) rep n
  | .raise => ∀ pad g rep n, caughtAt s = some (pad, g) →
      NumberError H s.mem (s.regs 10) rep n → Raised F t pad g ∧
      ∃ mid, H.Release (throwScratch .raise s) s.mem mid rep (n + 25) ∧
        H.Release (throwScratch .raise s) mid t.mem (s.regs 10) 16
  | .begin => Back s t ∧ H.Quiet (throwScratch .begin s) s.mem t.mem ∧ F.caught t.mem
  | .finish => Back s t ∧ H.Quiet (throwScratch .finish s) s.mem t.mem

/-- The contract for the six functions, selected by the program counter. -/
def throwLibrary (H : Heap (Data p)) (F : Flight H) : Library where
  ready s := ∃ k : ThrowService, s.pc = k.base ∧ AbiEntry p k.depth s ∧ k.needs H F s
  reply s t := ∀ k : ThrowService, s.pc = k.base → k.effect H F s t

end BtcLean.Impl.ISA.RV64.CoreSpend
