import BtcLean.Impl.ISA.RV64.ExecuteShaCall

/-!
  # RV64 hash caller storage at SHA-256 entry

  Checked claims:
  * The prologue clears the caller's output without touching any
    return link, the result pointer or the saved key pointer.
  * The earlier protected words outside the caller's frame survive.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

/-- All stores through the SHA-256 call lie in the hash frame. -/
theorem shaStores_framed (m : Memory) (sp link ptr : Word) :
    Framed m (shaStores m sp link ptr) sp 296 := by
  intro a n gap
  have kept := shaClearBytes_framed (shaSpills m sp link ptr) (sp + 144) 20 le_rfl
  exact (kept _ _ (gap.storeField 144 20 (by decide))).trans (shaSpills_framed _ _ _ _ _ _ gap)

/-- The link at the new stack pointer and the pointer spill retain
the incoming arguments. The enclosing link and result slot survive. -/
theorem shaStores_saved (m : Memory) (sp link ptr : Word) :
    let out := shaStores m sp link ptr
    readLE out (sp + 16) 8 = link ∧
    readLE out (sp + 168) 8 = ptr ∧
    readLE out (sp + 136) 8 = readLE m (sp + 136) 8 ∧
    readLE out (sp + 240) 8 = readLE m (sp + 240) 8 := by
  have same (off : Word)
      (gap : ∀ i : Fin 8, 20 ≤ (off + word i.val - 144).toNat) :=
    shaClearBytes_framed (shaSpills m sp link ptr) (sp + 144) 20 le_rfl _ _
      (DisjointRead.atOffsets sp (src := off) gap)
  simp (disch := decide) only [shaStores, same]
  simp (disch := decide) only [shaSpills, DisjointRead.read_field,
    readLE_store64, and_self]

private theorem cleared (m : Memory) (a : Word) (j n : Nat) (hj : j < n) :
    shaClearBytes m a n (a + word j) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [shaClearBytes, storeLE]
    split
    · simp
    · apply ih
      by_contra! bad
      have eq : j = n := by omega
      subst j
      simp_all

/-- The twenty bytes reserved for the Hash160 result are zero at the SHA call. -/
theorem shaStores_zero (m : Memory) (sp link ptr : Word) (j : Nat) (hj : j < 20) :
    shaStores m sp link ptr (sp + 144 + word j) = 0 :=
  cleared _ _ j 20 hj

end BtcLean.Impl.ISA.RV64.Execute
