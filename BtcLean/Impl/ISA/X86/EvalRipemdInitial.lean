import BtcLean.Impl.ISA.Core.RipemdState
import BtcLean.Impl.ISA.X86.VerifyUnlockShaInitial

/-!
  # The x86-64 RIPEMD-160 initial state

  The constructor mixes a vector load from the constant table with
  a scalar immediate from the linked text. Its 96-byte receiver
  differs from the SHA-256 object.

  Checked claims:
  * The IV, immediate and count stores establish the common initial state.
  * Other bytes survive apart from one temporary guard slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

open BtcLean.Impl.Btcd.RiscV (readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (readText)
open Scan (Framed)

variable {ctx slot guard : Word}

/-- The mapped pair of 64-bit IV halves encodes the first
four RIPEMD words in little-endian order. -/
theorem ripemdWords (iv : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV m) :
    readLE m coreAMD64Ripemd160IVBase 8 = 0xefcdab8967452301 ∧
    readLE m (coreAMD64Ripemd160IVBase + 8) 8 = 0x1032547698badcfe := by
  have eq := readText (by decide) iv
  exact ⟨(eq 0 8 (by decide)).trans (by decide +kernel),
    (eq 8 8 (by decide)).trans (by decide +kernel)⟩

/-- The constructor saves the guard and resets the byte count. -/
def ripemdReset (m : Memory) (ctx slot guard : Word) :=
  storeLE 8 (storeLE 8 m slot (readLE m guard 8)) (ctx + 88) 0

/-- A four-byte immediate initializes the fifth chaining word. -/
def ripemdLast (m : Memory) (ctx slot guard : Word) :=
  storeLE 4 (ripemdReset m ctx slot guard) (ctx + 16) 0xffffffffc3d2e1f0

/-- The final vector store installs the two halves loaded by MOVDQA. -/
def ripemdInit (m : Memory) (ctx slot guard : Word) :=
  storeLE 8 (storeLE 8 (ripemdLast m ctx slot guard) ctx 0xefcdab8967452301)
    (ctx + 8) 0x1032547698badcfe

/-- The writes after saving the guard stay inside the 96-byte receiver. -/
theorem ripemdFrame :
    Framed (storeLE 8 m slot (readLE m guard 8)) (ripemdInit m ctx slot guard) ctx 96 := by
  unfold ripemdInit
  apply Framed.write (by decide)
  have atZero := Framed.write (m := storeLE 8 m slot (readLE m guard 8))
    (heap := ripemdLast m ctx slot guard) (sp := ctx) (size := 96) (off := 0) (width := 8)
    (v := 0xefcdab8967452301) (by decide)
    (Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl)))
  simpa using atZero

/-- Reading back the vector and scalar stores gives all five
independent RIPEMD words and count zero. -/
theorem ripemdInitial (m : Memory) (ctx slot guard : Word) :
    Core.Ripemd.Initial (ripemdInit m ctx slot guard) ctx := by
  have gap : DisjointRead ctx 8 (ctx + 88) 8 := by
    simpa using DisjointRead.atOffsets ctx (dst := 0) (src := 88) (width := 8)
      (count := 8) (by decide)
  have wit : DisjointRead ctx 8 (ctx + 16) 4 := by
    simpa using DisjointRead.atOffsets ctx (dst := 0) (src := 16) (width := 8)
      (count := 4) (by decide)
  let data := ripemdInit m ctx slot guard
  have first : readLE data ctx 8 = 0xefcdab8967452301 := by
    unfold data ripemdInit
    have earlier : DisjointRead (ctx + 8) 8 ctx 8 := by
      simpa using DisjointRead.atOffsets ctx (dst := 8) (src := 0) (width := 8)
        (count := 8) (by decide)
    rw [earlier.read_store, Scan.read_eight]
  have second : readLE data (ctx + 8#64) 8 = 0x1032547698badcfe := Scan.read_eight ..
  have lo := readHalves (m := data) (ctx := ctx)
  have hi := readHalves (m := data) (ctx := ctx + 8#64)
  rw [first] at lo
  rw [second, BitVec.add_assoc] at hi
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · change (readLE data (ctx + 0#64) 4).truncate 32 = 0x67452301
      rw [BitVec.add_zero]
      exact lo.1
    · exact lo.2
    · exact hi.1
    · exact hi.2
    · change (readLE data (ctx + 16) 4).truncate 32 = 0xc3d2e1f0
      unfold data ripemdInit ripemdLast
      simp (disch := decide) only [DisjointRead.read_field, wit.read_store]
      rw [readLE_store32]
      rfl
  unfold ripemdInit ripemdLast ripemdReset
  simp (disch := decide) only [DisjointRead.read_field, gap.read_store]
  exact Scan.read_eight ..

end BtcLean.Impl.ISA.X86.Eval.Hash
