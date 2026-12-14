import BtcLean.Impl.ISA.RV64.ExecuteRipemdWrite

/-!
  # The RIPEMD-160 frame up to the first method call

  Checked claims:
  * All stores are confined to the 168-byte frame and caller slots.
  * The saved link and slice pointer remain available, and the
    enclosing caller's link is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- These are the memory changes before the first linked method call. -/
def beforeWrite (m : Memory) (sp link ptr : Word) : Memory :=
  let saved := ripemdSpills m sp link ptr
  let cleared := shaClearBytes saved (sp + 176) 20
  ripemdInit (clearReceiver cleared sp 13) sp

/-- The cleared receiver is inside the wrapper's frame. -/
theorem clearReceiver_framed (m : Memory) (sp : Word) (n : Nat) (fit : n ≤ 13) :
    Framed m (clearReceiver m sp n) sp 208 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    apply Framed.write _ (ih (by omega))
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Installing the chaining words changes only the wrapper's own fields. -/
theorem ripemdInit_framed (m : Memory) (sp : Word) :
    Framed m (ripemdInit m sp) sp 208 := by
  unfold ripemdInit
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- No disjoint read changes before Write. -/
theorem beforeWrite_framed (m : Memory) (sp link ptr : Word) :
    Framed m (beforeWrite m sp link ptr) sp 208 := by
  intro a n gap
  have clear := shaClearBytes_framed (ripemdSpills m sp link ptr) (sp + 176) 20 le_rfl
  exact (ripemdInit_framed _ _ _ _ gap).trans
    ((clearReceiver_framed _ _ 13 le_rfl _ _ gap).trans
      ((clear _ _ (gap.storeField 176 20 (by decide))).trans (ripemdSpills_framed _ _ _ _ _ _ gap)))

/-- The link and pointer saved on entry remain intact after the
receiver stores. The enclosing caller's link also survives. -/
theorem beforeWrite_saved (m : Memory) (sp link ptr : Word) :
    let out := beforeWrite m sp link ptr
    readLE out sp 8 = link ∧ readLE out (sp + 168) 8 = readLE m (sp + 168) 8 ∧
    readLE out (sp + 200) 8 = ptr := by
  have same (off : Word) (gap : ∀ i : Fin 8, 20 ≤ (off + word i.val - 176).toNat) :=
    shaClearBytes_framed (ripemdSpills m sp link ptr) (sp + 176) 20 le_rfl _ _
      (DisjointRead.atOffsets sp (src := off) gap)
  have first : readLE (beforeWrite m sp link ptr) (sp + 0) 8 = link := by
    simp (disch := decide) only [beforeWrite, ripemdInit, clearReceiver, Nat.reduceAdd,
      Nat.reduceMul, DisjointRead.read_field, same]
    simp (disch := decide) only [ripemdSpills, DisjointRead.read_field, Scan.read_eight]
  refine ⟨by simpa using first, ?_⟩
  simp (disch := decide) only [beforeWrite, ripemdInit, clearReceiver, Nat.reduceAdd,
    Nat.reduceMul, DisjointRead.read_field, same]
  simp (disch := decide) only [ripemdSpills, DisjointRead.read_field, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.RV64.Execute
