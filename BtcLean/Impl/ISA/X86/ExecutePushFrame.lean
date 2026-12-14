import BtcLean.Impl.ISA.X86.ExecutePushStore

/-!
  # The x86-64 frame and stack slot after a data push

  The two prologues and the call write within the low 152 bytes.
  The only other stores increase the main stack depth and install
  the slice in the next available slot.

  Checked claims:
  * The dispatcher and opcode method can read their saved links.
  * The depth and new item read back exactly as in StackPush.write.
  * Reads outside the spills, depth and item retain their values.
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

variable {main ptr len capacity : Word} {d slots : Nat}

/-- The backing array has a free slot and misses the engine, the
execution frame, the script and opcode metadata, and the write barrier.
The engine's depth update misses the script, tables and barrier too. -/
structure PushSpace (p : Permissions) (sp vm main data : Word) (size d slots : Nat) : Prop where
  /-- The next push fits the current allocation. -/
  room : d < slots
  /-- The depth belongs to a writable engine. -/
  write : UserSpan p.writable vm 440
  /-- Each represented stack slot is writable. -/
  items : UserSpan p.writable main (24 * slots)
  /-- The stack allocation misses both methods' call frames. -/
  frame : DisjointRead main (24 * slots) sp 440
  /-- Pushed headers lie outside the engine. -/
  away : DisjointRead main (24 * slots) vm 440
  /-- The backing array misses the live script and tables. -/
  array : OutsideTables main (24 * slots) data size
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The engine misses the live script and tables. -/
  engine : OutsideTables vm 440 data size btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- Updating the depth preserves the write barrier. -/
  flag : DisjointRead vm 440 btcdAMD64Barrier 4
  /-- Publishing the item preserves the write barrier. -/
  slotFlag : DisjointRead main (24 * slots) btcdAMD64Barrier 4

variable {size : Nat}

/-- The represented array fits in the address space. In particular its
capacity is a nonnegative, signed machine integer. -/
theorem PushSpace.bound (h : PushSpace p sp vm main data size d slots) :
    24 * slots ≤ 2 ^ 64 ∧ slots < 2 ^ 63 := by
  have := h.items.1
  omega

/-- The next 24-byte slot lies inside the allocated backing store. -/
theorem PushSpace.fits (h : PushSpace p sp vm main data size d slots) :
    24 * d + 24 ≤ 24 * slots := by
  have := h.room
  omega

/-- The combined opcode and dispatcher spills with the three slice
arguments supplied by Step. -/
def pushSpills (m : Memory) (sp vm ptr len capacity : Word) : Memory :=
  jumpStoresWith (sliceStores m sp ptr) sp vm ptr len capacity

/-- All spills lie below the caller's saved slots. -/
theorem pushSpills_framed (m : Memory) (sp vm ptr len capacity : Word) :
    Framed m (pushSpills m sp vm ptr len capacity) sp 152 := by
  unfold pushSpills jumpStoresWith sliceStores opcodeStores
  iterate 8
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The two prologues, call and payload append give the exact memory
visible on the return to Step. -/
def pushMemory (m : Memory) (sp vm main : Word) (d : Nat) (ptr len capacity : Word) : Memory :=
  StackPush.write (pushSpills m sp vm ptr len capacity) vm main d ptr len capacity

/-- Only the prologue spills, stack depth and one item can change
between the entry to executeOpcode and its return. -/
theorem pushMemory_read {a : Word} {n : Nat}
    (frame : DisjointRead sp 152 a n) (depth : DisjointRead (vm + 296) 8 a n)
    (item : DisjointRead (StackPush.slot main d) 24 a n)
    (m : Memory) (ptr len capacity : Word) :
    readLE (pushMemory m sp vm main d ptr len capacity) a n = readLE m a n :=
  (StackPush.read depth item _ _ _ _).trans (pushSpills_framed _ _ _ _ _ _ _ _ frame)

/-- The checked returns can recover both links and their frame
pointers after the prologues and the in-place append. -/
theorem pushMemory_links (apart : DisjointRead sp 440 vm 440)
    (outside : DisjointRead (StackPush.slot main d) 24 sp 440)
    (link : readLE m (sp + 120) 8 = btcdAMD64EngineStepBase + 331)
    (ptr len capacity : Word) :
    let out := pushMemory m sp vm main d ptr len capacity
    readLE out (sp + 32) 8 = sp + 112 ∧
    readLE out (sp + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624 ∧
    readLE out (sp + 112) 8 = sp + 368 ∧
    readLE out (sp + 120) 8 = btcdAMD64EngineStepBase + 331 := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 440) :
      readLE (pushMemory m sp vm main d ptr len capacity) (sp + off) 8 =
        readLE (pushSpills m sp vm ptr len capacity) (sp + off) 8 := by
    simpa only [pushMemory, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      StackPush.read ((apart.flip.storeField 296 8 (by decide)).field off.toNat 8 fits)
        (outside.field off.toNat 8 fits) (pushSpills m sp vm ptr len capacity) ptr len capacity
  dsimp only
  rw [same 32 (by decide), same 40 (by decide), same 112 (by decide), same 120 (by decide)]
  simp (disch := decide) only [pushSpills, jumpStoresWith, sliceStores, opcodeStores,
    DisjointRead.read_field, Scan.read_eight, link]
  trivial

/-- The pre-existing header is unchanged by either prologue. -/
theorem pushSpills_stack (apart : DisjointRead sp 440 vm 440)
    (stack : SliceAt m (vm + 288) main (word d) (word slots))
    (ptr len capacity : Word) :
    SliceAt (pushSpills m sp vm ptr len capacity) (vm + 288) main (word d) (word slots) := by
  have clear : DisjointRead sp 152 vm 440 := fun i hi => le_trans (by decide) (apart i hi)
  have frame := pushSpills_framed m sp vm ptr len capacity
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    frame _ _ (clear.field 288 8 (by decide)), frame _ _ (clear.field 296 8 (by decide)),
    frame _ _ (clear.field 304 8 (by decide))] at stack ⊢
  exact stack

end BtcLean.Impl.ISA.X86.Execute
