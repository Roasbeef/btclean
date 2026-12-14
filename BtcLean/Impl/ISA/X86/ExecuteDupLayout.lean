import BtcLean.Impl.ISA.X86.ExecuteDupCall

/-!
  # The x86-64 dispatcher and DupN stack layout

  The helper argument slots come from the base of the dispatch
  frame. The caller's saved words and links lie above those slots.

  Checked claims:
  * The call link leaves the old stack slice readable.
  * The full append preserves all reads outside the spills, depth
    and new slice, including both enclosing return links.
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
  {sp vm fs main ptr len cap : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.X86.NewEngine (child)

variable {slots size : Nat} {data : Word}

/-- The helper reserves 128 bytes below the link, which the dispatcher
pushes from a stack pointer 64 bytes below the common base. -/
def dupBase (sp : Word) : Word := sp + (-200)

/-- The dispatcher's current stack pointer is 136 above the helper base. -/
theorem dupTop (sp : Word) : dupBase sp + 136 = sp + (-64) := by
  rw [dupBase, BitVec.add_assoc]
  rfl

/-- The extra memory needed below the existing Step region. -/
structure DupFrame (p : Permissions) (live : Word → Prop) (old vm main : Word) (slots : Nat) :
    Prop where
  /-- The helper reads the saved BP and its pushed return link. -/
  read : UserSpan p.readable (dupBase (child old)) 148
  /-- The CALL, frame and argument stores are writable. -/
  write : UserSpan p.writable (dupBase (child old)) 148
  /-- Protected inputs outside NewEngine survive these stores. -/
  outside : ∀ a n, Span live a n → DisjointRead old 296 a n →
    DisjointRead (dupBase (child old)) 148 a n
  /-- The extra frame misses the engine. -/
  engine : DisjointRead (dupBase (child old)) 148 vm 440
  /-- The extra frame misses the stack array. -/
  array : DisjointRead (dupBase (child old)) 148 main (24 * slots)
  /-- The helper can read the source slice. -/
  items : UserSpan p.readable main (24 * slots)

/-- The dispatcher pushes the return link at the helper's incoming RSP. -/
def dupCall (m : Memory) (sp : Word) : Memory :=
  storeLE 8 m (sp + 128) (btcdAMD64DispatchOpcodeBase + 1264)

/-- The link store preserves each field of a separate slice. -/
theorem dupCall_slice {a : Word} (gap : DisjointRead sp 148 a 24)
    (slice : SliceAt m a ptr len cap) : SliceAt (dupCall m sp) a ptr len cap := by
  have same (k : Nat) (fits : k + 8 ≤ 24) :=
    ((gap.storeField 128 8 (by decide)).field k 8 fits).read_store m
      (btcdAMD64DispatchOpcodeBase + 1264)
  exact ⟨(same 0 (by decide)).trans slice.1, (same 8 (by decide)).trans slice.2.1,
    (same 16 (by decide)).trans slice.2.2⟩

/-- The call and callee together modify only the spills, receiver
depth and destination header. -/
theorem dupCall_read {a : Word} {n : Nat}
    (frame : DisjointRead sp 148 a n) (depth : DisjointRead (vm + 296) 8 a n)
    (item : DisjointRead (StackPush.slot main (d + 1)) 24 a n)
    (m : Memory) (bp ptr len cap : Word) :
    readLE (dupMemory (dupCall m sp) sp vm bp main d ptr len cap) a n = readLE m a n :=
  (dupMemory_read frame depth item _ _ _ _ _).trans
    ((frame.storeField 128 8 (by decide)).read_store _ _)

/-- The stack update preserves every slot in the 440-byte Step region. -/
theorem dupCall_stack (space : PushSpace p sp vm main data size (d + 1) slots)
    (gap : DisjointRead sp 440 vm 440) (m : Memory) (ptr len cap : Word)
    (k : Nat) (bound : k + 8 ≤ 440) :
    readLE (dupMemory (dupCall m (dupBase sp)) (dupBase sp) vm (sp + 32) main d ptr len cap)
      (sp + word k) 8 = readLE m (sp + word k) 8 := by
  apply dupCall_read _ ((gap.flip.storeField 296 8 (by decide)).field k 8 bound)
    ((space.frame.storeField _ _ space.fits).field k 8 bound)
  apply DisjointRead.atOffsets
  intro i
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceNeg]
  omega

end BtcLean.Impl.ISA.X86.Execute
