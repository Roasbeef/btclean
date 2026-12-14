import BtcLean.Impl.ISA.X86.ExecuteSwitchFields

/-!
  # Preserving the selected locking header across DropN

  The conversion can reuse its argument slots. It must retain the two
  script headers and Step's saved pointer into the engine in addition
  to the ordinary live fields.

  Checked claims:
  * The checked conversion leaves all switch inputs available.
  * The unlocking item still refers to the exact original payload.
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

/-- The extra live regions are the tokenizer pointer and both script headers. -/
def SwitchLive (live protect : Word → Prop) (old vm pair main : Word) : Prop :=
  DropLive live protect old vm main ∧ Span protect (child old + 360) 8 ∧
    Span protect pair 48

/-- The first DropN conversion preserves the fields used to enter the
locking script, the protected inputs and all occupied headers. -/
theorem SwitchFields.droppedAt
    (data : SwitchFields heap (child old) vm pair (r 0) (r 3) (r 1) main bp ra (word d))
    (regions : SwitchLive live protect old vm pair main)
    (kept : Preserved live old 296 m heap)
    (span : Span protect main (24 * d)) (depth : d ≤ 1000)
    (free : StackClear live old) (clear : Clear old vm 440) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (away : DisjointRead main (24 * 1003) vm 440)
    (apart : DisjointRead vm 440 pair 48)
    (engine : Allocated p live old vm 440)
    (keep : ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
      DisjointRead (vm + 160) 8 a n → readLE out a n = readLE heap a n) :
    SwitchFields out (child old) vm pair (r 0) (r 3) (r 1) main bp ra (word d) ∧
    Preserved live old 296 m out ∧
    ∀ off n : Nat, off + n ≤ 24 * d →
      readLE out (main + word off) n = readLE heap (main + word off) n := by
  obtain ⟨bounds, ptr, array⟩ := regions
  have gap := separate clear
  have lower {a : Word} {n : Nat} (outside : DisjointRead (child old) 440 a n) :
      DisjointRead (child old) 152 a n := fun i hi => le_trans (by decide) (outside i hi)
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (idx : ∀ j : Fin n, 8 ≤ (off + BitVec.ofNat 64 j.val - 160).toNat) :
      readLE out (vm + off) n = readLE heap (vm + off) n :=
    keep _ _ (by simpa using bounds.engine.field off.toNat n fits)
      (lower (by simpa using gap.field off.toNat n fits)) (DisjointRead.atOffsets vm idx)
  have preserved : Preserved live old 296 m out := fun a n alive safe =>
    (keep _ _ (alive.mono bounds.original) (lower (separate (free a n alive safe)))
      ((engine.apart alive).storeField 160 8 (by decide))).trans (kept _ _ alive safe)
  have under : DisjointRead (child old) 152 (child old + 360) 80 := by
    simpa using (show DisjointRead (child old + 0#64) 152 (child old + 360) 80 from
      DisjointRead.atOffsets _ (by decide))
  refine ⟨⟨data.saved.keep ?_, ?_, ?_, ?_, ?_,
    (same _ _ (by decide) (by decide)).trans data.version,
    (same _ _ (by decide) (by decide)).trans data.array, ?_, ?_⟩, preserved, ?_⟩
  · intro off fits
    have safe : DisjointRead (child old) 152 (child old + 368) 72 := by
      simpa using (show DisjointRead (child old + 0#64) 152 (child old + 368) 72 from
        DisjointRead.atOffsets _ (by decide))
    exact keep _ _ (bounds.stack.field off 8 fits) (safe.field off 8 fits)
      (((gap.flip.storeField 160 8 (by decide)).field 368 72 (by decide)).field off 8 fits)
  · simp (disch := decide) only [PushContext, same]
    simpa only [PushContext] using data.context
  · simp (disch := decide) only [Plain, same]
    exact data.plain
  · simp (disch := decide) only [CleanOff, same]
    exact data.clean
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using data.header
  · have eq (off : Word) (fit : off.toNat + 8 ≤ 48) :
        readLE out (pair + off) 8 = readLE heap (pair + off) 8 :=
      keep _ _ (by simpa using array.field off.toNat 8 fit)
        (lower (by simpa using (separate headers).field off.toNat 8 fit))
        (by simpa using (apart.storeField 160 8 (by decide)).field off.toNat 8 fit)
    simp (disch := decide) only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, eq]
    simpa only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] using data.slice
  · exact (keep _ _ ptr (by simpa using under.field 0 8 (by decide))
      ((gap.flip.storeField 160 8 (by decide)).field 360 8 (by decide))).trans data.dest
  · intro off n fits
    exact keep _ _ (span.field off n fits) (lower (outside.flip.field off n (by omega)))
      ((away.flip.storeField 160 8 (by decide)).field off n (by omega))

/-- The first DropN conversion preserves the fields used to enter the
locking script, the protected inputs and the first pushed slice. -/
theorem SwitchFields.dropped
    (data : SwitchFields heap (child old) vm pair (r 0) (r 3) (r 1) main bp ra)
    (regions : SwitchLive live protect old vm pair main)
    (kept : Preserved live old 296 m heap)
    (item : PushItem p heap main script bytes.length 0 sigCap.toNat 0 token)
    (ctx : ParseInput p live m old g script sigCap bytes)
    (free : StackClear live old) (clear : Clear old vm 440) (headers : Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (away : DisjointRead main (24 * 1003) vm 440)
    (apart : DisjointRead vm 440 pair 48)
    (engine : Allocated p live old vm 440)
    (keep : ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
      DisjointRead (vm + 160) 8 a n → readLE out a n = readLE heap a n) :
    SwitchFields out (child old) vm pair (r 0) (r 3) (r 1) main bp ra ∧
    Preserved live old 296 m out ∧
    PushItem p out main script bytes.length 0 sigCap.toNat 0 token := by
  obtain ⟨fields, live, same⟩ := data.droppedAt (d := 1) regions kept regions.1.item
    (by decide) free clear headers outside away apart engine keep
  exact ⟨fields, live, item.keep ctx kept live same⟩

end BtcLean.Impl.ISA.X86.Execute
