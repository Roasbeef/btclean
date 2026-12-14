import BtcLean.Impl.ISA.X86.ExecuteVerifierRegion

/-!
  # Reading the x86-64 verifier fields after success

  Checked claims:
  * All thirteen words and the four-byte method agree with the
    argument spills and the selected registers before the clear.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- The record contains the original receiver, signature, signature
prefix, key, locking script and hash method, in that order. -/
theorem recordWords (m : Memory) (sp : Word) (r : Nat → Word) :
    let heap := recordResult m sp r true
    readLE heap (sp + 80) 8 = r 1 ∧
    readLE heap (sp + 88) 8 = readLE m (sp + 216) 8 ∧
    readLE heap (sp + 96) 8 = r 6 ∧
    readLE heap (sp + 104) 8 = r 8 ∧
    readLE heap (sp + 112) 8 = readLE m (sp + 216) 8 ∧
    readLE heap (sp + 120) 8 = r 10 ∧
    readLE heap (sp + 128) 8 = r 8 ∧
    readLE heap (sp + 136) 8 = readLE m (sp + 192) 8 ∧
    readLE heap (sp + 144) 8 = readLE m (sp + 200) 8 ∧
    readLE heap (sp + 152) 8 = readLE m (sp + 208) 8 ∧
    readLE heap (sp + 160) 8 = r 2 ∧
    readLE heap (sp + 168) 8 = r 7 ∧
    readLE heap (sp + 176) 8 = r 11 ∧
    (readLE heap (sp + 184) 4).truncate 32 = (r 0).truncate 32 := by
  simp (disch := apply DisjointRead.atOffsets sp; decide) only
    [recordResult, ↓reduceIte, recordStores, lastFields, prefixFields, keyFields,
      DisjointRead.read_store, Scan.read_eight, Btcd.RiscV.readLE_store32]
  repeat' constructor

end BtcLean.Impl.ISA.X86.Execute
