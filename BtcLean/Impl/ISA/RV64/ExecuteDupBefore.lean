import BtcLean.Impl.ISA.RV64.ExecuteDupPath

/-!
  # Stack contents at the RV64 OP_DUP invocation

  The call to Next updates the tokenizer and uses two stack frames.
  The caller keeps its occupied data stack and control fields.

  Checked claims:
  * All slots and the engine's control flags survive the read.
  * The opcode call leaves the original input bytes outside its stores.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

open BtcLean.Impl.ISA.Core.Heap (Preserved)
variable {out : Memory} {raw : Word}

/-- The Step and Next stores leave the entire stack allocation intact. -/
theorem ReadEffects.keepSlots (effects : ReadEffects out heap (base old) vm)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003)) :
    PriorSlots main 1003 out heap := by
  have link : Apart (Next.frame (base old)) main (24 * 1003) := by
    rw [← pushTop, Next.frame, BitVec.add_assoc]
    exact h.separate.storeField 72 8 (by decide)
  have upper : DisjointRead (base old) 296 main (24 * 1003) := by
    rw [← pushTop]
    exact array.storeField 176 296 (by decide)
  intro i hi off fits
  have slot {a : Word} {k : Nat} (gap : DisjointRead a k main (24 * 1003)) :
      DisjointRead a k (StackPush.slot main i + off) 8 := by
    simpa [StackPush.slot, word] using
      (gap.field (24 * i) 24 (by omega)).field off.toNat 8 fits
  exact effects.keep (slot upper) (slot link) (slot (h.away.storeField 176 88 (by decide)))

/-- The linked token read does not change the flags, BIP16 marker or
witness program pointer. -/
theorem ReadEffects.keepControl (effects : ReadEffects out heap (base old) vm)
    (clear : Clear old vm 440) : PushControl vm out heap := by
  have field (off : Word) (k : Nat) (fits : off.toNat + k ≤ 440)
      (safe : ∀ j : Fin k, 88 ≤ (off + word j.val - 176).toNat) :
      readLE heap (vm + off) k = readLE out (vm + off) k := by
    obtain ⟨stack, link⟩ := separate (clear.field fits)
    exact effects.keep stack link (DisjointRead.atOffsets vm safe)
  simp (disch := decide) only [PushControl, field, and_self]

/-- The OP_DUP stores preserve all original live regions outside
the constructor when the deeper callee frame misses them as well. -/
theorem dupKept (h : PushStack p (dispatchBase old) vm main d 1003)
    (kept : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440)
    (items : Allocated p (roots live vm pair) old main (24 * 1003))
    (free : StackClear live old) (frame : DispatchStack p live old vm main)
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (raw : Word) (count : Nat) (value len cap : Word) :
    Preserved live old 296 m
      (dupMemory heap (dispatchBase old) vm main raw count d value len cap) := by
  intro a k span away
  have spill := pushApart (frame.outside a k span away) (free a k span away)
  have obj := engine.apart span
  have size : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  have slot := (items.apart (span.mono fun _ x => Or.inl (Or.inl x))).storeField _ _ size
  exact (dupMemory_read spill (extra a k span away) (obj.storeField 376 8 (by decide))
    (obj.storeField 296 8 (by decide)) slot _ _ _ _ _ _).trans (kept a k span away)

end BtcLean.Impl.ISA.RV64.Execute
