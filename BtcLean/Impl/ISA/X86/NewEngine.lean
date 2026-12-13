import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.ErrorValue
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Script selection and the first call in the x86-64 Go constructor

  The common frame starts eight bytes below the new RSP and includes
  the incoming argument spill slots. Every store is checked against
  this frame before fetching the next block.

  Checked claims:
  * A valid input index passes the signed bounds checks.
  * The selected script header and incoming arguments survive the frame stores.
  * With at least one nonempty script, the first call requests a 440-byte Engine.
  * With sufficient stack and two empty scripts, execution reaches
    runtime.convT with error code 10, the linked message address and
    its length. The return link and caller state are still available.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem above {a b : Word} (lt : a.toNat < b.toNat) :
    ¬(decide (b.toNat < a.toNat) || b == a) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun h => h.elim (Nat.not_lt_of_ge lt.le) (fun e => Nat.ne_of_gt lt (congrArg _ e))

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp : Word} {f : Flags} {fs : Word}

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (frame : Framed m heap sp 296)
    (run : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine heap →
      Framed m heap sp 296 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "advance " image:ident safe:ident : tactic =>
  `(tactic|
    (apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

local macro "spill " stack:ident write:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only
       [$stack:term, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd]
     refine ⟨Spend.xSlot $write (by decide), ?_⟩))

variable {i count : Nat}

/-- The selected script header, saved caller registers and incoming
arguments survive in the constructor's 296-byte stack area. -/
structure Spills (orig m : Memory) (sp : Word) (r : Nat → Word) (script len cap : Word) :
    Prop where
  /-- The selected unlocking script length is saved for the tokenizer. -/
  length : readLE m (sp + 72#64) 8 = len
  /-- The capacity accompanies the selected slice. -/
  capacity : readLE m (sp + 80#64) 8 = cap
  /-- The unlocking script begins at the pointer in the selected input. -/
  ptr : readLE m (sp + 112#64) 8 = script
  /-- The caller's frame pointer is saved by the initial PUSH. -/
  bp : readLE m (sp + 192#64) 8 = r 5
  /-- The caller's return address survives the prologue. -/
  link : readLE m (sp + 200#64) 8 = readLE orig (sp + 200#64) 8
  /-- The fetcher interface table is preserved. -/
  itab : readLE m (sp + 208#64) 8 = readLE orig (sp + 208#64) 8
  /-- The fetcher interface data is preserved. -/
  fetcher : readLE m (sp + 216#64) 8 = readLE orig (sp + 216#64) 8
  /-- The caller supplies the locking script pointer. -/
  pk : readLE m (sp + 224#64) 8 = r 0
  /-- The locking script length is preserved. -/
  pkLength : readLE m (sp + 232#64) 8 = r 3
  /-- The locking script capacity is preserved. -/
  pkCap : readLE m (sp + 240#64) 8 = r 1
  /-- The transaction pointer is preserved. -/
  tx : readLE m (sp + 248#64) 8 = r 7
  /-- The unscaled input index is preserved. -/
  index : readLE m (sp + 256#64) 8 = r 6
  /-- The low 32 bits of R8 hold the flags. -/
  flags : (readLE m (sp + 264#64) 4).truncate 32 = (r 8).truncate 32
  /-- The signature cache pointer is preserved. -/
  sigCache : readLE m (sp + 272#64) 8 = r 9
  /-- The sighash cache pointer is preserved. -/
  hashCache : readLE m (sp + 280#64) 8 = r 10
  /-- The input amount is preserved. -/
  amount : readLE m (sp + 288#64) 8 = r 11

set_option maxHeartbeats 3200000 in
-- Checking all spills and reading them back exceeds the default heartbeat budget.
/-- The constructor checks the index, reads its scriptSig header and
saves both scripts and the incoming arguments before branching on the
length of the selected scriptSig. -/
theorem selectInput {len : Nat}
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (stack : r 4 = sp + 200)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ (fun s =>
      s.pc = (if word len != 0 then btcdAMD64NewEngineBase + 244
        else btcdAMD64NewEngineBase + 165) ∧
      s.regs 4 = sp + 8 ∧ s.regs 5 = sp + 192 ∧ s.regs 3 = r 3 ∧ s.regs 14 = r 14 ∧
      s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
      Framed m s.mem sp 296 ∧ Spills m s.mem sp r e.script (word len) e.cap) := by
  have initial : Framed m m sp 296 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (by exact above room)]
  x86_block mapped
  iterate 2
    spill stack write
    advance mapped safe
  -- Check both bounds before dereferencing the selected input.
  rw [ite_eq_right (by exact fun h => (not_lt_of_ge e.nonneg) (of_decide_eq_true h))]
  rename_i image frame
  x86_block image
  simp only [zeroAdd]
  refine ⟨e.size.1, ?_⟩
  rw [e.size.read frame]
  rw [ite_eq_right (by exact fun h => (not_le_of_gt e.lt) (of_decide_eq_true h))]
  x86_block image
  iterate 9
    spill stack write
    advance mapped safe
  -- The pointer slice and the script header survive all argument spills.
  rename_i loaded filled
  simp only [zeroAdd]
  refine ⟨e.data.1, ?_⟩
  rw [e.data.read filled]
  simp only [addZero]
  refine ⟨e.slot.1, ?_⟩
  rw [e.slot.read filled]
  refine ⟨e.length.1, ?_⟩
  rw [e.length.read filled]
  spill stack write
  advance mapped safe
  rename_i second header
  simp only [zeroAdd]
  refine ⟨e.ptr.1, ?_⟩
  rw [e.ptr.read header]
  spill stack write
  advance mapped safe
  rename_i third before
  simp only [zeroAdd]
  refine ⟨e.capacity.1, ?_⟩
  rw [e.capacity.read before]
  spill stack write
  advance mapped safe
  rename_i ready full
  refine ⟨?_, _, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, full, ?_⟩
  · dsimp only
    split <;> decide
  · rfl
  constructor <;> dsimp only <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, readLE_store32]

/-- The constructor is about to box a three-word error. CALL has pushed
the continuation below the frame, leaving the saved registers intact. -/
def Arguments (m : Memory) (r : Nat → Word) (sp fs : Word) (s : State) : Prop :=
  s.pc = btcdAMD64ConvTBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
  s.regs 0 = errorType btcdAMD64ErrorITab ∧ s.regs 3 = sp + 128 ∧
  Framed m s.mem sp 296 ∧ readLE s.mem (sp + 0#64) 8 = btcdAMD64NewEngineBase + 223 ∧
  readLE s.mem (sp + 192#64) 8 = r 5 ∧ readLE s.mem (sp + 200#64) 8 = readLE m (sp + 200#64) 8 ∧
  readLE s.mem (sp + 128#64) 8 = 10 ∧ readLE s.mem (sp + 136#64) 8 = 0xad607b ∧
  readLE s.mem (sp + 144#64) 8 = 44

/-- From the linked entry, two empty scripts reach the runtime with
the exact error type and payload. Each access is permitted. -/
theorem enter (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count 0)
    (pk : r 3 = 0)
    (stack : r 4 = sp + 200)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ (Arguments m r sp fs) := by
  obtain ⟨user, ⟨pc, regs, flags, heap, tls⟩, path, dest, top, bp, len, thread,
    segment, lo, hi, full, saved⟩ :=
    selectInput (f := f) (fs := fs) mapped ex safe write e stack guard room
  dsimp only at dest top bp len thread segment lo hi full saved
  change pc = btcdAMD64NewEngineBase + 165 at dest
  subst pc tls
  suffices h : CheckedArrives p ⟨btcdAMD64NewEngineBase + 165, regs, flags, heap, fs⟩
      (Arguments m r sp fs) by
    obtain ⟨_, t, run, result⟩ := h
    exact ⟨user, t, path.trans run, result⟩
  have ready := full.mapped safe mapped
  x86_block ready
  rw [len, pk, ite_eq_right (by decide)]
  x86_block ready
  iterate 3
    spill top write
    advance mapped safe
  spill top write
  apply resume mapped safe
  · apply Framed.write
    · decide
    · assumption
  intro final done
  refine ⟨by change btcdAMD64ConvTBase.toNat < 2 ^ 47; decide, _, .refl, rfl,
    BitVec.add_zero _, bp, thread, rfl, lo, hi, rfl, rfl, done, ?_⟩
  dsimp only
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, saved.bp, saved.link,
    true_and]
  decide

private theorem Spills.push {heap : Memory} {script len cap link : Word}
    (saved : Spills m heap sp r script len cap) :
    Spills m (storeLE 8 heap (sp + 0#64) link) sp r script len cap := by
  constructor <;> simp (disch := decide) only [DisjointRead.read_field]
  · exact saved.length
  · exact saved.capacity
  · exact saved.ptr
  · exact saved.bp
  · exact saved.link
  · exact saved.itab
  · exact saved.fetcher
  · exact saved.pk
  · exact saved.pkLength
  · exact saved.pkCap
  · exact saved.tx
  · exact saved.index
  · exact saved.flags
  · exact saved.sigCache
  · exact saved.hashCache
  · exact saved.amount

/-- The first allocation receives the linked Engine descriptor in RAX.
The CALL instruction pushes its continuation into the reserved low slot. -/
def Request (m : Memory) (r : Nat → Word) (sp fs script len cap : Word) (s : State) : Prop :=
  s.pc = btcdAMD64NewObjectBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = r 14 ∧ s.fsBase = fs ∧ s.regs 46 = r 46 ∧ s.regs 47 = r 47 ∧
  s.regs 0 = btcdAMD64EngineTypeBase ∧ Framed m s.mem sp 296 ∧
  readLE s.mem (sp + 0#64) 8 = btcdAMD64NewEngineBase + 261 ∧
  Spills m s.mem sp r script len cap

/-- For a valid input with either script nonempty, the constructor
requests storage for the engine and saves both script headers. -/
theorem requestEngine {len : Nat}
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (safe : DisjointRead sp 296 btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (write : UserSpan p.writable sp 296)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count len)
    (nonempty : word len ≠ 0 ∨ r 3 ≠ 0)
    (stack : r 4 = sp + 200)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩
      (Request m r sp fs e.script (word len) e.cap) := by
  obtain ⟨user, ⟨pc, regs, flags, heap, tls⟩, path, dest, top, bp, pk, thread,
    segment, lo, hi, full, saved⟩ :=
    selectInput (f := f) (fs := fs) mapped ex safe write e stack guard room
  dsimp only at dest top bp pk thread segment lo hi full saved
  subst pc tls
  have ready := full.mapped safe mapped
  have alloc (g : Flags) : CheckedArrives p ⟨btcdAMD64NewEngineBase + 244, regs, g, heap, fs⟩
      (Request m r sp fs e.script (word len) e.cap) := by
    x86_block ready
    spill top write
    apply resume mapped safe
    · apply Framed.write
      · decide
      · assumption
    intro final done
    refine ⟨by change btcdAMD64NewObjectBase.toNat < 2 ^ 47; decide, _, .refl, rfl,
      BitVec.add_zero _, bp, thread, rfl, lo, hi, rfl, done, Scan.read_eight .., saved.push⟩
  suffices h : CheckedArrives p
      ⟨if word len != 0 then btcdAMD64NewEngineBase + 244 else btcdAMD64NewEngineBase + 165,
        regs, flags, heap, fs⟩ (Request m r sp fs e.script (word len) e.cap) by
    obtain ⟨_, t, run, result⟩ := h
    exact ⟨user, t, path.trans run, result⟩
  split
  · exact alloc flags
  rename_i zero
  have nz : r 3 ≠ 0 := nonempty.resolve_left (by simpa using zero)
  x86_block ready
  rw [pk, ite_eq_left (by simpa using nz)]
  exact alloc _

/-- The type pointer in the first request names a 440-byte Engine object. -/
theorem Request.size {script len cap : Word} {s : State}
    (h : Request m r sp fs script len cap s)
    (descriptor : Mapped btcdAMD64EngineTypeBase btcdAMD64EngineType m)
    (away : DisjointRead sp 296 btcdAMD64EngineTypeBase btcdAMD64EngineType.size) :
    readLE s.mem (s.regs 0) 8 = 440 := by
  obtain ⟨_, _, _, _, _, _, _, ty, frame, _⟩ := h
  have now := frame.mapped away descriptor
  have obs := BtcLean.Impl.Btcd.RiscV.Text.readText (by decide +kernel) now 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at obs
  rw [ty, obs]
  decide +kernel

end BtcLean.Impl.ISA.X86.NewEngine
