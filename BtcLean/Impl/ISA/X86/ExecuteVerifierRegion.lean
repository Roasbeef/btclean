import BtcLean.Impl.ISA.X86.ExecuteVerifierRet

/-!
  # The x86-64 verifier record's write footprint

  Checked claims:
  * The linked stores on either branch affect only the caller's
    112-byte result buffer.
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


/-- Either path starts from an entirely cleared result. Success writes
the measured receiver, arguments, script bytes' header and hash method. -/
def recordResult (m : Memory) (sp : Word) (r : Nat → Word) (ok : Bool) : Memory :=
  let zero := storeLE 112 m (sp + 80) 0
  if ok then recordStores zero sp r else zero

private theorem field {heap : Memory} {off x : Word} {n : Nat}
    (fit : 80 ≤ off.toNat ∧ off.toNat + n ≤ 192)
    (prev : Framed m heap (sp + 80) 112) :
    Framed m (storeLE n heap (sp + off) x) (sp + 80) 112 := by
  have pos : sp + off = sp + 80 + word (off.toNat - 80) := by
    rw [BitVec.add_assoc, show (80 : Word) = word 80 by rfl, word, word,
      ← BitVec.ofNat_add, Nat.add_sub_of_le fit.1]
    simp
  rw [pos]
  apply Framed.write _ prev
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The full output leaves the saved frame pointer, return link and
all input slots outside its exact write extent. -/
theorem recordFramed (m : Memory) (sp : Word) (r : Nat → Word) (ok : Bool) :
    Framed m (recordResult m sp r ok) (sp + 80) 112 := by
  have blank : Framed m (storeLE 112 m (sp + 80) 0) (sp + 80) 112 :=
    fun _ _ free => free.read_store ..
  cases ok
  · exact blank
  simp only [recordResult, ↓reduceIte, recordStores, lastFields, prefixFields, keyFields]
  iterate 14 apply field (by decide)
  exact blank

end BtcLean.Impl.ISA.X86.Execute
