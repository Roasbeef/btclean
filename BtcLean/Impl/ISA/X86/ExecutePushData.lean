import BtcLean.Impl.ISA.X86.ExecutePushDrop

/-!
  # Live x86-64 stack data at the script boundary

  Before DropN the sequence proof describes every occupied slot.
  The terminal condition reads just the top slot. The conversion
  contract here protects that header, the original script, engine
  and saved links. It makes no claim about lower slots afterwards.

  Checked claims:
  * Dropping the empty alternate stack leaves the caller, flags,
    engine context, main depth and current top item available.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- The last pushed item, the engine fields used after Step, and
the original protected reads remain available at the script boundary.
The depth is one greater than the last slot number. -/
structure PushData (live : Word → Prop) (m : Memory)
    (old vm main buf len capacity index : Word) (d : Nat) (out : Memory) : Prop where
  /-- The script index and the three script contexts are known. -/
  plain : Plain out vm index
  /-- The condition method accepts a stack with more than one item. -/
  clean : CleanOff out vm
  /-- The engine still identifies the original backing array and depth. -/
  header : SliceAt out (vm + 288) main (word (d + 1)) 1003
  /-- The last slot still points into the original script. -/
  item : SliceAt out (StackPush.slot main d) buf len capacity
  /-- All original protected reads survive. -/
  kept : Preserved live old 296 m out

/-- The terminal opcode-index write and the linked DropN conversion
preserve the top slot and every field needed to finish Step. -/
theorem PushData.dropped
    (data : PushData live m old vm main buf len capacity 1 d heap)
    (saved : SavedCalls heap (child old) vm bp ra)
    (regions : DropLive live protect old vm (StackPush.slot main d))
    (free : StackClear live old) (clear : Clear old vm 440)
    (item : DisjointRead (StackPush.slot main d) 24 (child old) 440)
    (obj : DisjointRead (StackPush.slot main d) 24 vm 440)
    (engine : Allocated p live old vm 440)
    (keep : ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
      DisjointRead (vm + 160) 8 a n → readLE out a n = readLE heap a n) :
    SavedCalls out (child old) vm bp ra ∧ PushData live m old vm main buf len capacity 1 d out := by
  have apart := separate clear
  have lower {a : Word} {n : Nat} (gap : DisjointRead (child old) 440 a n) :
      DisjointRead (child old) 152 a n := fun i hi => le_trans (by decide) (gap i hi)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (idx : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 160).toNat) :
      readLE out (vm + off) n = readLE heap (vm + off) n :=
    keep _ _ (by simpa using regions.engine.field off.toNat n fits)
      (lower (by simpa using apart.field off.toNat n fits)) (DisjointRead.atOffsets vm idx)
  refine ⟨saved.keep ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off fits
    have gap : DisjointRead (child old + 0) 152 (child old + 368) 72 :=
      DisjointRead.atOffsets _ (by decide)
    simp at gap
    have upper := (apart.flip.field 368 72 (by decide)).field off 8 fits
    exact keep _ _ (regions.stack.field off 8 fits) (gap.field off 8 fits)
      (upper.storeField 160 8 (by decide))
  · simp (disch := decide) only [Plain, same]
    exact data.plain
  · simp (disch := decide) only [CleanOff, same]
    exact data.clean
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using data.header
  · have field (off : Word) (fits : off.toNat + 8 ≤ 24) :
        readLE out (StackPush.slot main d + off) 8 =
        readLE heap (StackPush.slot main d + off) 8 := by
      have eng := obj.flip.field off.toNat 8 fits
      simp only [BitVec.ofNat_toNat] at eng
      exact keep _ _ (by simpa using regions.item.field off.toNat 8 fits)
        (lower (by simpa using item.flip.field off.toNat 8 fits))
        (eng.storeField 160 8 (by decide))
    simp (disch := decide) only [SliceAt, field]
    exact data.item
  intro a k alive gap
  exact (keep _ _ (alive.mono regions.original) (lower (separate (free _ _ alive gap)))
    ((engine.apart alive).storeField 160 8 (by decide))).trans (data.kept _ _ alive gap)

end BtcLean.Impl.ISA.X86.Execute
