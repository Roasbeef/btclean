import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.ErrorValue
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Input selection in the RV64 Go constructor

  The common frame starts at the new SP and includes
  the incoming argument spill slots. Every store is checked against
  this frame before fetching the next block.

  Checked claims:
  * A valid input index passes the signed bounds checks. The frame
    contains the selected script header and original call arguments.
  * With sufficient stack and two empty scripts, execution reaches
    runtime.convT with error code 10, the linked message address and
    its length. The return link and caller state are still available.
  * With either length nonzero the constructor requests an Engine
    from the linked runtime. Its mapped type describes 440 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp : Word}

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (frame : Framed m heap sp 296)
    (run : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap →
      Framed m heap sp 296 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "advance " image:ident safe:ident : tactic =>
  `(tactic|
    (apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     rv_block current))

local macro "spill " stack:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only
       [$stack:term, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩))

variable {i count : Nat}

/-- The constructor frame contains the original call arguments and
the slice header read from the selected transaction input. -/
structure Spills (m : Memory) (sp : Word) (r : Nat → Word) (script len cap : Word) : Prop where
  /-- The caller's return link is saved at the bottom of the frame. -/
  link : readLE m (sp + 0#64) 8 = r 1
  /-- The selected unlocking script length is saved for the tokenizer. -/
  length : readLE m (sp + 72#64) 8 = len
  /-- The capacity accompanies the selected slice. -/
  capacity : readLE m (sp + 80#64) 8 = cap
  /-- The scaled index locates the transaction input again for the witness test. -/
  offset : readLE m (sp + 112#64) 8 = r 14 <<< 3
  /-- The unlocking script begins at the pointer in the selected input. -/
  ptr : readLE m (sp + 120#64) 8 = script
  /-- The caller supplies the locking script pointer. -/
  pk : readLE m (sp + 208#64) 8 = r 10
  /-- The locking script length is preserved. -/
  pkLength : readLE m (sp + 216#64) 8 = r 11
  /-- The locking script capacity is preserved. -/
  pkCap : readLE m (sp + 224#64) 8 = r 12
  /-- The transaction pointer is preserved. -/
  tx : readLE m (sp + 232#64) 8 = r 13
  /-- The unscaled input index is preserved. -/
  index : readLE m (sp + 240#64) 8 = r 14
  /-- The caller passes a 32-bit flag word. -/
  flags : (readLE m (sp + 248#64) 4).truncate 32 = (r 15).truncate 32
  /-- The signature cache pointer is preserved. -/
  sigCache : readLE m (sp + 256#64) 8 = r 16
  /-- The sighash cache pointer is preserved. -/
  hashCache : readLE m (sp + 264#64) 8 = r 17
  /-- The input amount is preserved. -/
  amount : readLE m (sp + 272#64) 8 = r 8
  /-- The fetcher interface table is preserved. -/
  itab : readLE m (sp + 280#64) 8 = r 9
  /-- The fetcher interface data is preserved. -/
  fetcher : readLE m (sp + 288#64) 8 = r 18

set_option maxHeartbeats 3000000 in
-- Checking the entire spill sequence and the final field reads exceeds the default budget.
/-- The linked constructor checks the input index, reads the selected
scriptSig header and spills the original arguments before testing the
two script lengths. -/
theorem selectInput {len : Nat} (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64NewEngineBase, r, m⟩ (fun t =>
      t.pc = (if word len != 0 then btcdRV64NewEngineBase + 214
        else btcdRV64NewEngineBase + 154) ∧
      t.regs 2 = sp ∧ t.regs 11 = r 11 ∧ t.regs 27 = r 27 ∧
      Framed m t.mem sp 296 ∧ Spills t.mem sp r e.script (word len) e.cap) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  iterate 5
    spill stack write aligned
    advance mapped safe
  -- Check both bounds before dereferencing the selected input.
  rw [ite_eq_right (by exact fun h => (not_lt_of_ge e.nonneg) (of_decide_eq_true h))]
  rename_i image frame
  rv_block image
  refine ⟨e.size.1, ?_⟩
  rw [e.size.read frame]
  rw [ite_eq_right (by exact fun h => (not_le_of_gt e.lt) (of_decide_eq_true h))]
  rv_block image
  iterate 11
    spill stack write aligned
    advance mapped safe
  -- The pointer slice and the script header survive all argument spills.
  rename_i loaded filled
  refine ⟨e.data.1, ?_⟩
  rw [e.data.read filled]
  spill stack write aligned
  advance mapped safe
  rename_i first picked
  refine ⟨e.slot.1, ?_⟩
  rw [e.slot.read picked]
  refine ⟨e.ptr.1, ?_⟩
  rw [e.ptr.read picked]
  spill stack write aligned
  advance mapped safe
  rename_i second header
  refine ⟨e.capacity.1, ?_⟩
  rw [e.capacity.read header]
  spill stack write aligned
  advance mapped safe
  rename_i third before
  refine ⟨e.length.1, ?_⟩
  rw [e.length.read before]
  spill stack write aligned
  advance mapped safe
  rename_i ready full
  refine ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, full, ?_⟩
  constructor <;> dsimp only <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, readLE_store32]

/-- The constructor is about to box a three-word error, with the link
and both the current and saved caller state visible at the call site. -/
def Arguments (m : Memory) (r : Nat → Word) (sp : Word) (s : State) : Prop :=
  s.pc = btcdRV64ConvTBase ∧ s.regs 1 = btcdRV64NewEngineBase + 192 ∧
  s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = errorType btcdRV64ErrorITab ∧
  s.regs 11 = sp + 136 ∧ Framed m s.mem sp 296 ∧
  readLE s.mem (sp + 0#64) 8 = r 1 ∧ readLE s.mem (sp + 136#64) 8 = 10 ∧
  readLE s.mem (sp + 144#64) 8 = 0x5ae763 ∧ readLE s.mem (sp + 152#64) 8 = 44

/-- From the linked entry, two empty scripts reach the runtime with
the exact error type and payload. Each access is permitted. -/
theorem enter (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count 0)
    (pk : r 11 = 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64NewEngineBase, r, m⟩ (Arguments m r sp) := by
  obtain ⟨⟨pc, regs, heap⟩, path, dest, top, len, thread, full, saved⟩ :=
    selectInput mapped ex safe write aligned e stack guard room
  dsimp only at dest top len thread full saved
  change pc = btcdRV64NewEngineBase + 154 at dest
  subst pc
  suffices h : CheckedArrives p ⟨btcdRV64NewEngineBase + 154, regs, heap⟩ (Arguments m r sp) by
    obtain ⟨t, run, result⟩ := h
    exact ⟨t, path.trans run, result⟩
  have ready := full.mapped safe mapped
  rv_block ready
  rw [len, pk, ite_eq_right (by decide)]
  rv_block ready
  iterate 3
    spill top write aligned
    advance mapped safe
  rename_i final done
  have linked := done.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, top, thread, rfl, ?_, done, ?_⟩
  · simp [put_apply, top]
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field, saved.link, true_and]
    exact ⟨Scan.read_eight .., Scan.read_eight .., Scan.read_eight ..⟩

/-- The memory and registers at the first allocation request. Only the
constructor's private slots and the caller's spill area have changed. -/
def Request (m : Memory) (r : Nat → Word) (sp script len cap : Word) (s : State) : Prop :=
  s.pc = btcdRV64NewObjectBase ∧ s.regs 1 = btcdRV64NewEngineBase + 226 ∧
  s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 10 = btcdRV64EngineTypeBase ∧
  Framed m s.mem sp 296 ∧ Spills s.mem sp r script len cap

private theorem request {heap : Memory} {regs : Nat → Word} {script len cap : Word}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine heap)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline heap)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (top : regs 2 = sp) (thread : regs 27 = r 27) (frame : Framed m heap sp 296)
    (saved : Spills heap sp r script len cap) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 214, regs, heap⟩
      (Request m r sp script len cap) := by
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, top, thread, rfl, frame, saved⟩

/-- Whenever either represented script has nonzero length the linked
constructor calls runtime.newobject for an Engine. Both input headers
and the original caller arguments are available on its stack. -/
theorem requestEngine {len : Nat}
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count len)
    (nonempty : word len ≠ 0 ∨ r 11 ≠ 0)
    (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64NewEngineBase, r, m⟩
      (Request m r sp e.script (word len) e.cap) := by
  obtain ⟨⟨pc, regs, heap⟩, path, dest, top, pk, thread, frame, saved⟩ :=
    selectInput mapped ex safe write aligned e stack guard room
  dsimp only at dest top pk thread frame saved
  subst pc
  have now := frame.mapped safe mapped
  have alloc := request now ex (frame.mapped jumpSafe jump) jumpEx top thread frame saved
  suffices h : CheckedArrives p
      ⟨if word len != 0 then btcdRV64NewEngineBase + 214 else btcdRV64NewEngineBase + 154,
       regs, heap⟩ (Request m r sp e.script (word len) e.cap) by
    obtain ⟨t, run, result⟩ := h
    exact ⟨t, path.trans run, result⟩
  split
  · exact alloc
  rename_i zero
  have nz : r 11 ≠ 0 := nonempty.resolve_left (by simpa using zero)
  rv_block now
  rw [pk, ite_eq_left (by simpa using nz)]
  exact alloc

/-- The type pointer selected by the constructor names a 440-byte
object in the mapped Go type metadata. -/
theorem Request.size {script len cap : Word} {s : State}
    (h : Request m r sp script len cap s)
    (descriptor : Mapped btcdRV64EngineTypeBase btcdRV64EngineType m)
    (away : DisjointRead sp 296 btcdRV64EngineTypeBase btcdRV64EngineType.size) :
    readLE s.mem (s.regs 10) 8 = 440 := by
  have now := h.2.2.2.2.2.1.mapped away descriptor
  have obs := Text.readText (by decide +kernel) now 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at obs
  rw [h.2.2.2.2.1, obs]
  decide +kernel

end BtcLean.Impl.ISA.RV64.NewEngine
