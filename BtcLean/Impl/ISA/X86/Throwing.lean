import BtcLean.Impl.ISA.X86.Constant
import BtcLean.Impl.ISA.X86.ThrowCode
import BtcLean.Impl.ISA.X86.ThrowLibrary

/-!
  # What an exception of x86-64 Core needs

  The theorems about numbers that are too long take these facts as one
  argument. It has the assumption about the C++ exception runtime, and the
  code and the constant data that an exception uses.

  Checked claims:
  * The exception tables and the text of the error keep their values while
    the interpreter works.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The library includes the exception runtime `F`. The code, the text and
the tables lie in memory. -/
structure Throwing (p : Permissions) (H : Heap (Data p)) (F : Flight H) (lib : Library)
    (S : Word × Nat) (base : Memory) : Prop where
  /-- The assumption about the runtime. -/
  cover : lib.Covers (throwLibrary H F)
  /-- The code that only an exception reaches. -/
  linked : ThrowLinked p base
  /-- The text of the error. -/
  text : Constant p H S base coreAMD64NumberTextBase coreAMD64NumberText
  /-- The exception tables. -/
  tables : ∀ e ∈ throwTables, ∀ i ∈ e.images, Constant p H S base (BitVec.ofNat 64 i.1) i.2

/-- The library has a C++ exception runtime, and the exception tables are in
memory. -/
def Throws (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) : Prop := ∃ F : Flight H, Throwing p H F lib S base

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base m : Memory} {mine : List (Word × Nat)} {k : Nat}

/-- The tables are in memory at every point of a handler's work. -/
theorem Throwing.loaded (h : Throwing p H F lib S base) (work : HeapWork H S base m mine k) :
    TablesLoaded p m := fun e mem i mem' =>
  ⟨(h.tables e mem i mem').now work, (h.tables e mem i mem').read⟩

/-- The text of the error. -/
def numberText : List UInt8 := "script number overflow".toUTF8.toList

/-- It has 22 characters. -/
theorem numberText_length : numberText.length = 22 := by decide +kernel

/-- strlen and memcpy find the text. -/
theorem Throwing.message (h : Throwing p H F lib S base) (work : HeapWork H S base m mine k) :
    CText p m coreAMD64NumberTextBase numberText := by
  have now := h.text.now work
  have length := numberText_length
  refine { read := length ▸ h.text.read, data := ?_, stop := ?_, plain := by decide +kernel }
  · have bytes : ShaReply.argument m coreAMD64NumberTextBase (word 22) =
        List.ofFn fun i : Fin 22 => UInt8.ofBitVec coreAMD64NumberText[i.val]! :=
      congrArg List.ofFn (funext fun i => congrArg UInt8.ofBitVec (now i.val (by
        have : i.val < 22 := i.isLt
        change i.val < 23
        omega)))
    rw [length, bytes]
    decide +kernel
  · rw [length]
    exact now 22 (by decide)

end BtcLean.Impl.ISA.X86.Interpreter
