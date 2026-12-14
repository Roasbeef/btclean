import BtcLean.Impl.ISA.X86.ExecuteDupRead

/-!
  # Memory effects of the linked x86-64 OP_DUP

  Step's saved calls, the scripts and all previous stack slots
  must remain available after the deeper helper returns.

  Checked claims:
  * The checked return preserves each live read outside the call frames.
  * Both the caller chain and the entire prior stack prefix survive.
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

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

/-- The opcode method modifies only its low spills, the separate DupN
frame, the two counter words and the new header. -/
theorem DupBack.read {a : Word} {k : Nat}
    (done : DupBack heap sp fs vm g main n d slots ptr len capacity w)
    (frame : DisjointRead sp 152 a k) (extra : DisjointRead (dupBase sp) 148 a k)
    (charged : DisjointRead (vm + 376) 8 a k) (depth : DisjointRead (vm + 296) 8 a k)
    (item : DisjointRead (StackPush.slot main (d + 1)) 24 a k) :
    readLE w.mem a k = readLE heap a k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := done
  rw [mem]
  exact (dupCall_read extra depth item _ _ _ _ _).trans (nopOutputAt_read n frame charged heap)

/-- The caller slots and protected reads survive every opcode store. -/
theorem DupBack.saved {sigLen : Word}
    (done : DupBack heap (child old) fs vm g main n d 1003 ptr len capacity w)
    (h : Success p live old fs vm pair m r script sigLen sigCap main alt s)
    (space : PushSpace p (child old) vm main data size (d + 1) 1003)
    (deep : DupFrame p live old vm main 1003)
    (free : StackClear live old) (gap : DisjointRead (child old) 440 vm 440)
    (links : SavedCalls heap (child old) vm bp ra)
    (keep : Preserved live old 296 m heap) :
    SavedCalls w.mem (child old) vm bp ra ∧ Preserved live old 296 m w.mem := by
  have engine := (returnedFrame h).engine
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, items, _, _⟩ := h
  constructor
  · apply links.keep
    intro off fits
    have low : DisjointRead (child old) 152 (child old + 368) 72 := by
      simpa using (show DisjointRead (child old + 0#64) 152 (child old + 368) 72 from
        DisjointRead.atOffsets _ (by decide))
    have extra : DisjointRead (dupBase (child old)) 148 (child old + 368) 72 :=
      DisjointRead.atOffsets _ (by decide)
    have frame := (gap.flip.field 368 72 (by decide)).field off 8 fits
    exact done.read (low.field off 8 fits) (extra.field off 8 fits)
      (frame.storeField 376 8 (by decide)) (frame.storeField 296 8 (by decide))
      (((space.frame.storeField _ _ space.fits).field 368 72 (by decide)).field off 8 fits)
  intro a k alive away
  have fr := separate (free a k alive away)
  have slot := items.apart (alive.mono fun _ ha => Or.inl (Or.inl ha))
  have clear := engine.apart alive
  exact (done.read (fun i hi => le_trans (by decide) (fr i hi))
    (deep.outside _ _ alive away) (clear.storeField 376 8 (by decide))
    (clear.storeField 296 8 (by decide)) (slot.storeField _ _ space.fits)).trans
      (keep a k alive away)

/-- All fields of the old stack prefix survive both the reader and
the OP_DUP path, even when the depth reaches 1,001. -/
theorem DupBack.previous
    (done : DupBack u.mem (child old) fs vm g main n d slots ptr len capacity w)
    (read : ReadOpcode p t (child old) vm data bytes pos cap dupToken rest ordinal (word count) u)
    (space : PushSpace p (child old) vm main data size (d + 1) slots)
    (deep : DupFrame p live old vm main slots)
    (off k : Nat) (fits : off + k ≤ 24 * (d + 1)) :
    readLE w.mem (main + word off) k = readLE t.mem (main + word off) k := by
  have bound := space.fits
  have low := space.frame.flip.field off k (by omega)
  have obj := space.away.flip.field off k (by omega)
  have prior := StackPush.previous main space.room space.bound.1
  exact (done.read (fun i hi => le_trans (by decide) (low i hi))
    (deep.array.field off k (by omega)) (obj.storeField 376 8 (by decide))
    (obj.storeField 296 8 (by decide)) (prior.field off k fits)).trans
      (read.kept low (obj.storeField 176 88 (by decide)))

end BtcLean.Impl.ISA.X86.Execute
