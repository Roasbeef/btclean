import BtcLean.Impl.ISA.X86.ExecuteDupStore

/-!
  # The frame and both stack slots after x86-64 DupN

  The helper leaves the original payload in place. Its working
  slots, the engine's main depth and the new slice are the entire
  write footprint.

  Checked claims:
  * The original top and its copy both name the original byte slice.
  * The saved caller link and frame pointer survive the append.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d slots : Nat}


variable {bp : Word}

/-- The checked stores first spill the arguments, then append after slot d. -/
def dupMemory (m : Memory) (sp vm bp main : Word) (d : Nat) (ptr len cap : Word) : Memory :=
  StackPush.write (dupSpills m sp vm bp) vm main (d + 1) ptr len cap

/-- No read outside the helper, depth word and new slot changes. -/
theorem dupMemory_read {a : Word} {n : Nat}
    (frame : DisjointRead sp 148 a n) (depth : DisjointRead (vm + 296) 8 a n)
    (item : DisjointRead (StackPush.slot main (d + 1)) 24 a n)
    (m : Memory) (bp ptr len cap : Word) :
    readLE (dupMemory m sp vm bp main d ptr len cap) a n = readLE m a n :=
  (StackPush.read depth item _ _ _ _).trans (dupSpills_framed _ _ _ _ _ _ frame)

/-- A slice outside the four spills retains its pointer, length and capacity. -/
theorem dupSpills_keep {a : Word}
    (apart : DisjointRead sp 148 a 24)
    (slice : SliceAt m a ptr len cap) (vm bp : Word) :
    SliceAt (dupSpills m sp vm bp) a ptr len cap := by
  have frame := dupSpills_framed m sp vm bp
  simp only [SliceAt, BitVec.ofNat_eq_ofNat, frame _ _ (apart.field 0 8 (by decide)),
    frame _ _ (apart.field 8 8 (by decide)), frame _ _ (apart.field 16 8 (by decide))] at slice ⊢
  exact slice

/-- The new header and the prior one both refer to exactly the same
slice. Only the depth changed in the receiver. -/
theorem dupFields (frame : DisjointRead sp 148 vm 440)
    (prior : DisjointRead sp 148 (StackPush.slot main d) 24)
    (away : DisjointRead main (24 * slots) vm 440)
    (head : SliceAt m (vm + 288) main (word (d + 1)) (word slots))
    (slice : SliceAt m (StackPush.slot main d) ptr len cap)
    (space : d + 1 < slots) (fits : 24 * slots ≤ 2 ^ 64) (bp : Word) :
    let out := dupMemory m sp vm bp main d ptr len cap
    SliceAt out (vm + 288) main (word (d + 2)) (word slots) ∧
    SliceAt out (StackPush.slot main d) ptr len cap ∧
    SliceAt out (StackPush.slot main (d + 1)) ptr len cap := by
  have held := dupSpills_keep (frame.field 288 24 (by decide)) head vm bp
  obtain ⟨larger, added⟩ := StackPush.fields (slots := slots) held
    (away.storeField (24 * (d + 1)) 24 (by omega)) ptr len cap
  refine ⟨larger, ?_, added⟩
  have depth := ((away.storeField (24 * d) 24 (by omega)).flip.storeField 296 8 (by decide))
  have old := (StackPush.previous (d := d + 1) (slots := slots) main space fits).field
    (24 * d) 24 (by omega)
  have same (k : Nat) (ok : k + 8 ≤ 24) :=
    dupMemory_read (prior.field k 8 ok) (depth.field k 8 ok) (old.field k 8 ok) m bp ptr len cap
  exact ⟨(same 0 (by decide)).trans slice.1, (same 8 (by decide)).trans slice.2.1,
    (same 16 (by decide)).trans slice.2.2⟩

/-- The callee's spill and the link saved by CALL both survive
the stack update. -/
theorem dupLinks (frame : DisjointRead sp 148 vm 440)
    (away : DisjointRead (StackPush.slot main (d + 1)) 24 sp 148)
    (link : readLE m (sp + 128) 8 = btcdAMD64DispatchOpcodeBase + 1264)
    (bp ptr len cap : Word) :
    let out := dupMemory m sp vm bp main d ptr len cap
    readLE out (sp + 120) 8 = bp ∧
      readLE out (sp + 128) 8 = btcdAMD64DispatchOpcodeBase + 1264 := by
  have same (k : Nat) (ok : k + 8 ≤ 148) :=
    StackPush.read ((frame.flip.storeField 296 8 (by decide)).field k 8 ok)
      (away.field k 8 ok) (dupSpills m sp vm bp) ptr len cap
  refine ⟨(same 120 (by decide)).trans ?_, (same 128 (by decide)).trans ?_⟩
  · simp (disch := decide) only [dupSpills, DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  · simp (disch := decide) only [dupSpills, DisjointRead.read_field]
    exact link

end BtcLean.Impl.ISA.X86.Execute
