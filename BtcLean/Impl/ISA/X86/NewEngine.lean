import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.ErrorValue
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # The empty-script test in the x86-64 Go constructor

  The common frame starts eight bytes below the new RSP and includes
  the incoming argument spill slots. Every store is checked against
  this frame before fetching the next block.

  Checked claims:
  * A valid input index passes the signed bounds checks.
  * With sufficient stack and two empty scripts, execution reaches
    runtime.convT with error code 10, the linked message address and
    its length. The return link and caller state are still available.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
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

set_option maxHeartbeats 2400000 in
-- Checking the entire spill sequence and the final field reads exceeds the default budget.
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
  -- The zero script lengths select the error path.
  rename_i ready full
  x86_block ready
  rw [ite_eq_right (by rw [pk]; decide)]
  x86_block ready
  iterate 3
    spill stack write
    advance mapped safe
  spill stack write
  apply resume mapped safe
  · apply Framed.write
    · decide
    · assumption
  intro final done
  refine ⟨by change btcdAMD64ConvTBase.toNat < 2 ^ 47; decide, _, .refl, rfl,
    BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, done, ?_⟩
  dsimp only
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, true_and]
  decide

end BtcLean.Impl.ISA.X86.NewEngine
