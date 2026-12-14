import BtcLean.Impl.ISA.X86.ExecuteRipemdCall

/-!
  # The exact SHA-256 digest passed to RIPEMD-160

  Checked claims:
  * Each destination byte equals its counterpart in the SHA-256
    return area, including every lane of the two unaligned stores.
  * The preceding input spill and the saved caller links survive.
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

/-- The two copied vectors and the new link remain inside the hash frame. -/
theorem ripemdStores_framed (m : Memory) (sp : Word) :
    Framed m (ripemdStores m sp) sp 448 := by
  unfold ripemdStores
  iterate 5 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The saved link, caller frames and argument spills survive the copy. -/
theorem ripemdStores_saved (m : Memory) (sp : Word) :
    let heap := ripemdStores m sp
    readLE heap (sp + 160#64) 8 = btcdAMD64Hash160Base + 87 ∧
    readLE heap (sp + 280#64) 8 = readLE m (sp + 280#64) 8 ∧
    readLE heap (sp + 288#64) 8 = readLE m (sp + 288#64) 8 ∧
    readLE heap (sp + 320#64) 8 = readLE m (sp + 320#64) 8 ∧
    readLE heap (sp + 384#64) 8 = readLE m (sp + 384#64) 8 := by
  simp (disch := decide) only [ripemdStores, DisjointRead.read_field, Scan.read_eight, and_self]

/-- Extracting one byte from a loaded word returns the corresponding memory byte. -/
theorem byteOfWord (m : Memory) (a : Word) (i : Fin 8) :
    ((readLE m a 8) >>> (8 * i.val)).truncate 8 = m (a + word i.val) := by
  obtain ⟨i, hi⟩ := i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE, word]

private theorem copiedWord (m : Memory) (sp : Word) (k : Fin 4) :
    readLE (ripemdStores m sp) (sp + 228#64 + word (8 * k.val)) 8 =
      readLE m (sp + 168#64 + word (8 * k.val)) 8 := by
  obtain ⟨i, hi⟩ := k
  interval_cases i <;> simp (disch := decide) only [ripemdStores, word, Nat.reduceMul,
    BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight]

/-- Each of the 32 bytes in the new argument is precisely the byte at
the same offset in the previous return area. -/
theorem ripemdStores_byte (m : Memory) (sp : Word) (j : Nat) (hj : j < 32) :
    ripemdStores m sp (sp + 228 + word j) = m (sp + 168 + word j) := by
  let k : Fin 4 := ⟨j / 8, by omega⟩
  let b : Fin 8 := ⟨j % 8, by omega⟩
  have off : 8 * k.val + b.val = j := by dsimp [k, b]; omega
  have eq := congrArg (fun v : Word => (v >>> (8 * b.val)).truncate 8) (copiedWord m sp k)
  have addr : word (8 * k.val) + word b.val = word j := by
    simp only [word, ← BitVec.ofNat_add, off]
  rw [byteOfWord _ _ b, byteOfWord _ _ b, BitVec.add_assoc (sp + 228#64),
    BitVec.add_assoc (sp + 168#64), addr] at eq
  exact eq

end BtcLean.Impl.ISA.X86.Execute
