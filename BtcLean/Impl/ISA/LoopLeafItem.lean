import BtcLean.Impl.ISA.LoopLeafCheck
import BtcLean.Impl.ISA.SliceReg
import BtcLean.Impl.ISA.Spend.TapscriptOpcode

/-!
  # The operands of a tapscript signature check in btcd's script loop

  The key and the signature are items that the opcode took off the main stack.
  Their bytes are inputs of the loop. The layout is the same on both
  architectures.

  Checked claims:
  * The signature check reads the bytes of both items.
  * An item with bytes has a pointer that is not nil.
  * The engine does not forbid keys of an unknown length.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Taproot (discourages)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {x : Item} {j : Job} {v : Visit}

/-- An item as an operand of the signature check. -/
theorem item_slice (seen : x.At p I m) (more : ∀ y, I y → J y ∧ heap y = m y) :
    SliceReg (fun y => p.readable y ∧ J y) heap x.ptr (word x.bytes.length) (word x.cap)
      x.bytes := by
  obtain ⟨span, bytes, short, fits, small⟩ := seen
  refine ⟨rfl, ?_, span.mono fun y own => ⟨own.1, (more y own.2).1⟩,
    ShaReply.reads rfl (by omega) fun i lt => ?_⟩
  · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fits, small⟩
  exact (more _ (span.2 i lt).2).2.trans (bytes i lt)

/-- An item with bytes has a pointer that is not nil, if address zero cannot be
read. -/
theorem item_some (seen : x.At p I m) (null : ¬p.readable 0) (some : 0 < x.bytes.length) :
    x.ptr ≠ 0 := by
  intro nil
  have read := (seen.1.2 0 some).1
  rw [nil] at read
  exact null read

/-- The engine does not forbid keys of an unknown length. -/
theorem Given.leaf_flag (g : Given j v m) (same : ∀ y, v.I y → heap y = m y) :
    discourages heap j.pl.vm = false := by
  have e := g.holds.engine
  have flags : Span v.I j.pl.vm 4 := by
    simpa using (e.fixed (j.pl.vm, 128) (by simp [fixedWords])).field 0 4 (by simp)
  unfold discourages
  rw [Taproot.read_kept same flags, e.flags]
  exact Spend.flagWord_upgradable _

end BtcLean.Impl.ISA.Loop
